import Erdos513.Certificates.IntervalDAG

/-! A memory-bounded certificate checker for shared real expression graphs.
The certificate proposes the enclosure of every node. Each step is checked
locally and each dependency is required to refer to an earlier node. A strong
induction proves enclosure of the graph's actual real semantics. Supplying
intermediate values is therefore a proof certificate, not an assumption. -/

namespace Erdos513.Certificates.IntervalKernel

deriving instance DecidableEq for RE

def Instr.refs : Instr → List ℕ
  | .input _ | .integer _ => []
  | .add i j | .mul i j => [i, j]
  | .neg i | .pow i _ | .inv i _ | .sqrt i _ => [i]

noncomputable def Instr.value (env refs : ℕ → ℝ) : Instr → ℝ
  | .input i => env i
  | .integer n => n
  | .add i j => refs i + refs j
  | .neg i => -refs i
  | .mul i j => refs i * refs j
  | .pow i n => refs i ^ n
  | .inv i _ => 1 / refs i
  | .sqrt i _ => Real.sqrt (refs i)

theorem Instr.value_congr (inst : Instr) (env f g : ℕ → ℝ)
    (h : ∀ i ∈ inst.refs, f i = g i) : inst.value env f = inst.value env g := by
  cases inst with
  | input _ => rfl
  | integer _ => rfl
  | add i j =>
    simp only [Instr.value, h i (by simp [Instr.refs]), h j (by simp [Instr.refs])]
  | neg i => simp only [Instr.value, h i (by simp [Instr.refs])]
  | mul i j =>
    simp only [Instr.value, h i (by simp [Instr.refs]), h j (by simp [Instr.refs])]
  | pow i _ => simp only [Instr.value, h i (by simp [Instr.refs])]
  | inv i _ => simp only [Instr.value, h i (by simp [Instr.refs])]
  | sqrt i _ => simp only [Instr.value, h i (by simp [Instr.refs])]

def Instr.checkRefs (E : ℕ) (inputs witnesses refs : ℕ → RE) : Instr → Option RE
  | .input i => some (inputs i)
  | .integer n => some (RE.ofInt E n)
  | .add i j => some ((refs i).add (refs j))
  | .neg i => some (refs i).neg
  | .mul i j => some (RE.mul E (refs i) (refs j))
  | .pow i n => some ((refs i).pow E n)
  | .inv i w => if (refs i).invCheck E (witnesses w) then some (witnesses w) else none
  | .sqrt i w => if (refs i).sqrtCheck E (witnesses w) then some (witnesses w) else none

theorem Instr.check_sound_of_refs (E : ℕ) (inputs witnesses : ℕ → RE)
    (env refs : ℕ → ℝ) (hinput : ∀ i, (inputs i).Encl E (env i))
    (bounds : ℕ → RE) (inst : Instr)
    (hr : ∀ i ∈ inst.refs, (bounds i).Encl E (refs i))
    (out : RE) (hc : inst.checkRefs E inputs witnesses bounds = some out) :
    out.Encl E (inst.value env refs) := by
  cases inst with
  | input i =>
    simp only [Instr.checkRefs, Option.some.injEq] at hc
    subst out
    exact hinput i
  | integer n =>
    simp only [Instr.checkRefs, Option.some.injEq] at hc
    subst out
    exact RE.ofInt_encl E n
  | add i j =>
    simp only [Instr.checkRefs, Option.some.injEq] at hc
    subst out
    exact RE.add_encl E _ _ _ _ (hr i (by simp [Instr.refs])) (hr j (by simp [Instr.refs]))
  | neg i =>
    simp only [Instr.checkRefs, Option.some.injEq] at hc
    subst out
    exact RE.neg_encl E _ _ (hr i (by simp [Instr.refs]))
  | mul i j =>
    simp only [Instr.checkRefs, Option.some.injEq] at hc
    subst out
    exact RE.mul_encl E _ _ _ _ (hr i (by simp [Instr.refs])) (hr j (by simp [Instr.refs]))
  | pow i n =>
    simp only [Instr.checkRefs, Option.some.injEq] at hc
    subst out
    exact RE.pow_encl E _ _ (hr i (by simp [Instr.refs])) n
  | inv i w =>
    by_cases h : (bounds i).invCheck E (witnesses w) = true
    · simp [Instr.checkRefs, h] at hc
      subst out
      exact RE.invCheck_sound E _ _ _ (hr i (by simp [Instr.refs])) h
    · simp [Instr.checkRefs, h] at hc
  | sqrt i w =>
    by_cases h : (bounds i).sqrtCheck E (witnesses w) = true
    · simp [Instr.checkRefs, h] at hc
      subst out
      exact RE.sqrtCheck_sound E _ _ _ (hr i (by simp [Instr.refs])) h
    · simp [Instr.checkRefs, h] at hc

namespace Annotated

inductive Table (α : Type) where
  | leaf : α → Table α
  | branch : ℕ → Table α → Table α → Table α

/-- A proof-transparent table lookup. Balanced certificate trees keep kernel
lookup logarithmic; there is no native evaluator or trusted lookup oracle. -/
def Table.get (fallback : α) : Table α → ℕ → α
  | .leaf a, i => if i = 0 then a else fallback
  | .branch cut left right, i =>
      if i < cut then left.get fallback i else right.get fallback (i - cut)

structure Graph where
  size : ℕ
  node : ℕ → Option Instr

/-- The actual real graph value. Proposed interval values and inverse/square
root witnesses do not appear in this definition. Non-earlier references have
the explicit value zero; successful certificates exclude those references. -/
noncomputable def value (graph : Graph) (env : ℕ → ℝ) (i : ℕ) : ℝ :=
  match graph.node i with
  | none => 0
  | some inst => inst.value env (fun j => if _h : j < i then value graph env j else 0)
termination_by i

/-- A checked graph node has its usual algebraic meaning, with no fallback
branches remaining. This is useful when identifying a graph's outputs with
explicit mathematical expressions. -/
theorem value_at (graph : Graph) (env : ℕ → ℝ) (i : ℕ) (inst : Instr)
    (hnode : graph.node i = some inst) (hprior : ∀ j ∈ inst.refs, j < i) :
    value graph env i = inst.value env (value graph env) := by
  rw [value, hnode]
  apply Instr.value_congr
  intro j hj
  simp only [dite_eq_left (hprior j hj)]

def checkNode (E : ℕ) (inputs witnesses : ℕ → RE) (graph : Graph)
    (bounds : ℕ → RE) (i : ℕ) : Bool :=
  match graph.node i with
  | none => false
  | some inst =>
      inst.refs.all (fun j => decide (j < i)) &&
      match inst.checkRefs E inputs witnesses bounds with
      | none => false
      | some out => decide (out = bounds i)

def checkRange (E : ℕ) (inputs witnesses : ℕ → RE) (graph : Graph)
    (bounds : ℕ → RE) (start count : ℕ) : Bool :=
  (List.range count).all fun j => checkNode E inputs witnesses graph bounds (start + j)

theorem checkRange_sound (E : ℕ) (inputs witnesses : ℕ → RE) (graph : Graph)
    (bounds : ℕ → RE) (start count : ℕ)
    (hc : checkRange E inputs witnesses graph bounds start count = true)
    (i : ℕ) (hlo : start ≤ i) (hhi : i < start + count) :
    checkNode E inputs witnesses graph bounds i = true := by
  have hmem : i - start ∈ List.range count := by simp; omega
  have h := List.all_eq_true.mp hc (i - start) hmem
  simpa only [Nat.add_sub_of_le hlo] using h

theorem check_sound (E : ℕ) (inputs witnesses : ℕ → RE) (graph : Graph)
    (bounds : ℕ → RE) (env : ℕ → ℝ) (hinput : ∀ i, (inputs i).Encl E (env i))
    (hc : ∀ i < graph.size, checkNode E inputs witnesses graph bounds i = true)
    (i : ℕ) (hi : i < graph.size) :
    (bounds i).Encl E (value graph env i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hc' := hc i hi
    cases hg : graph.node i with
    | none => simp [checkNode, hg] at hc'
    | some inst =>
      simp only [checkNode, hg, Bool.and_eq_true] at hc'
      have hprior : ∀ j ∈ inst.refs, j < i := by
        intro j hj
        simpa only [decide_eq_true_eq] using List.all_eq_true.mp hc'.1 j hj
      cases ho : inst.checkRefs E inputs witnesses bounds with
      | none => simp [ho] at hc'
      | some out =>
        have heq : out = bounds i := by
          simpa only [ho, decide_eq_true_eq] using hc'.2
        subst out
        rw [value, hg]
        apply Instr.check_sound_of_refs E inputs witnesses env _ hinput bounds inst _ _ ho
        intro j hj
        have hji := hprior j hj
        simp only [dite_eq_left hji]
        exact ih j hji (by omega)

theorem positive_of_check (E : ℕ) (inputs witnesses : ℕ → RE) (graph : Graph)
    (bounds : ℕ → RE) (env : ℕ → ℝ) (hinput : ∀ i, (inputs i).Encl E (env i))
    (hc : ∀ i < graph.size, checkNode E inputs witnesses graph bounds i = true)
    (i : ℕ) (hi : i < graph.size) (hp : 0 < (bounds i).lower) :
    0 < value graph env i := by
  have he := (RE.encl_iff_scaled E _ _).mp
    (check_sound E inputs witnesses graph bounds env hinput hc i hi)
  have hpr : (0 : ℝ) < (bounds i).lower := by exact_mod_cast hp
  have hs : (0 : ℝ) < 2^E := by positivity
  nlinarith [he.1]

end Annotated
end Erdos513.Certificates.IntervalKernel
