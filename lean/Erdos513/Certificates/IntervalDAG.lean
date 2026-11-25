import Erdos513.Certificates.IntervalExpr

/-! A shared-expression (straight-line program) version of the proved interval
checker.  Every real instruction refers to the array of values already
computed.  References outside that array have the specified value zero on
both sides; thus even malformed references cannot invalidate soundness.

Inverse and square-root instructions carry an index into an untrusted witness
vector.  Their real semantics do not depend on this vector.  The same program
can therefore be checked on many input boxes with different witnesses. -/

namespace Erdos513.Certificates.IntervalKernel

def intervalRead (E : ℕ) (state : Array RE) (i : ℕ) : RE :=
  (state[i]?).getD (RE.ofInt E 0)

noncomputable def realRead (state : Array ℝ) (i : ℕ) : ℝ :=
  (state[i]?).getD 0

def StateEncl (E : ℕ) (bounds : Array RE) (values : Array ℝ) : Prop :=
  bounds.size = values.size ∧
  ∀ i, (intervalRead E bounds i).Encl E (realRead values i)

theorem StateEncl.empty (E : ℕ) : StateEncl E #[] #[] := by
  constructor
  · rfl
  · intro i
    simp only [intervalRead, realRead, Array.getElem?_empty, Option.getD_none]
    simpa only [Int.cast_zero] using RE.ofInt_encl E 0

theorem StateEncl.push {E : ℕ} {bounds : Array RE} {values : Array ℝ}
    (hs : StateEncl E bounds values) (a : RE) (x : ℝ) (ha : a.Encl E x) :
    StateEncl E (bounds.push a) (values.push x) := by
  constructor
  · simp only [Array.size_push, hs.1]
  · intro i
    by_cases hi : i = bounds.size
    · simpa only [intervalRead, realRead, Array.getElem?_push, ← hs.1, hi,
        ite_true, Option.getD_some] using ha
    · simpa only [intervalRead, realRead, Array.getElem?_push, ← hs.1, hi,
        ite_false] using hs.2 i

inductive Instr where
  | input : ℕ → Instr
  | integer : ℤ → Instr
  | add : ℕ → ℕ → Instr
  | neg : ℕ → Instr
  | mul : ℕ → ℕ → Instr
  | pow : ℕ → ℕ → Instr
  | inv : ℕ → ℕ → Instr
  | sqrt : ℕ → ℕ → Instr

noncomputable def Instr.eval (env : ℕ → ℝ) (state : Array ℝ) : Instr → ℝ
  | .input i => env i
  | .integer n => n
  | .add i j => realRead state i + realRead state j
  | .neg i => - realRead state i
  | .mul i j => realRead state i * realRead state j
  | .pow i n => realRead state i ^ n
  | .inv i _ => 1 / realRead state i
  | .sqrt i _ => Real.sqrt (realRead state i)

def Instr.check (E : ℕ) (inputs witnesses : ℕ → RE) (state : Array RE) :
    Instr → Option RE
  | .input i => some (inputs i)
  | .integer n => some (RE.ofInt E n)
  | .add i j => some ((intervalRead E state i).add (intervalRead E state j))
  | .neg i => some (intervalRead E state i).neg
  | .mul i j => some (RE.mul E (intervalRead E state i) (intervalRead E state j))
  | .pow i n => some ((intervalRead E state i).pow E n)
  | .inv i w =>
      if (intervalRead E state i).invCheck E (witnesses w) then some (witnesses w)
      else none
  | .sqrt i w =>
      if (intervalRead E state i).sqrtCheck E (witnesses w) then some (witnesses w)
      else none

theorem Instr.check_sound (E : ℕ) (inputs witnesses : ℕ → RE) (env : ℕ → ℝ)
    (hinput : ∀ i, (inputs i).Encl E (env i)) (bounds : Array RE) (values : Array ℝ)
    (hs : StateEncl E bounds values) (inst : Instr) (out : RE)
    (hc : inst.check E inputs witnesses bounds = some out) :
    out.Encl E (inst.eval env values) := by
  cases inst with
  | input i =>
    simp only [Instr.check, Option.some.injEq] at hc
    subst out
    exact hinput i
  | integer n =>
    simp only [Instr.check, Option.some.injEq] at hc
    subst out
    exact RE.ofInt_encl E n
  | add i j =>
    simp only [Instr.check, Option.some.injEq] at hc
    subst out
    exact RE.add_encl E _ _ _ _ (hs.2 i) (hs.2 j)
  | neg i =>
    simp only [Instr.check, Option.some.injEq] at hc
    subst out
    exact RE.neg_encl E _ _ (hs.2 i)
  | mul i j =>
    simp only [Instr.check, Option.some.injEq] at hc
    subst out
    exact RE.mul_encl E _ _ _ _ (hs.2 i) (hs.2 j)
  | pow i n =>
    simp only [Instr.check, Option.some.injEq] at hc
    subst out
    exact RE.pow_encl E _ _ (hs.2 i) n
  | inv i w =>
    by_cases h : (intervalRead E bounds i).invCheck E (witnesses w) = true
    · simp [Instr.check, h] at hc
      subst out
      exact RE.invCheck_sound E _ _ _ (hs.2 i) h
    · simp [Instr.check, h] at hc
  | sqrt i w =>
    by_cases h : (intervalRead E bounds i).sqrtCheck E (witnesses w) = true
    · simp [Instr.check, h] at hc
      subst out
      exact RE.sqrtCheck_sound E _ _ _ (hs.2 i) h
    · simp [Instr.check, h] at hc

abbrev Program := List Instr

noncomputable def Program.eval (env : ℕ → ℝ) : Program → Array ℝ → Array ℝ
  | [], state => state
  | inst :: rest, state => Program.eval env rest (state.push (inst.eval env state))

def Program.check (E : ℕ) (inputs witnesses : ℕ → RE) : Program → Array RE → Option (Array RE)
  | [], state => some state
  | inst :: rest, state => do
      let out ← inst.check E inputs witnesses state
      Program.check E inputs witnesses rest (state.push out)

theorem Program.check_sound (E : ℕ) (inputs witnesses : ℕ → RE) (env : ℕ → ℝ)
    (hinput : ∀ i, (inputs i).Encl E (env i)) (prog : Program)
    (bounds : Array RE) (values : Array ℝ) (hs : StateEncl E bounds values)
    (out : Array RE) (hc : prog.check E inputs witnesses bounds = some out) :
    StateEncl E out (prog.eval env values) := by
  induction prog generalizing bounds values with
  | nil =>
    simp only [Program.check, Option.some.injEq] at hc
    subst out
    exact hs
  | cons inst rest ih =>
    cases hi : inst.check E inputs witnesses bounds with
    | none => simp [Program.check, hi] at hc
    | some a =>
      simp [Program.check, hi] at hc
      exact ih (bounds.push a) (values.push (inst.eval env values))
        (hs.push a _ (Instr.check_sound E inputs witnesses env hinput bounds values hs inst a hi)) hc

def Program.checkPositive (E : ℕ) (inputs witnesses : ℕ → RE)
    (prog : Program) (outputs : List ℕ) : Bool :=
  match prog.check E inputs witnesses #[] with
  | none => false
  | some state => outputs.all fun i => decide (0 < (intervalRead E state i).lower)

theorem Program.checkPositive_sound (E : ℕ) (inputs witnesses : ℕ → RE) (env : ℕ → ℝ)
    (hinput : ∀ i, (inputs i).Encl E (env i)) (prog : Program) (outputs : List ℕ)
    (hc : prog.checkPositive E inputs witnesses outputs = true) (i : ℕ) (hi : i ∈ outputs) :
    0 < realRead (prog.eval env #[]) i := by
  cases hrun : prog.check E inputs witnesses #[] with
  | none => simp [Program.checkPositive, hrun] at hc
  | some state =>
    simp only [Program.checkPositive, hrun] at hc
    have hp : 0 < (intervalRead E state i).lower := by
      have hh := List.all_eq_true.mp hc i hi
      simpa only [decide_eq_true_eq] using hh
    have hs := Program.check_sound E inputs witnesses env hinput prog #[] #[]
      (StateEncl.empty E) state hrun
    have he := (RE.encl_iff_scaled E _ _).mp (hs.2 i)
    have hpr : (0:ℝ) < (intervalRead E state i).lower := by exact_mod_cast hp
    have hscale : (0:ℝ) < 2^E := by positivity
    nlinarith [he.1]

end Erdos513.Certificates.IntervalKernel
