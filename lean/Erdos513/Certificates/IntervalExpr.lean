import Erdos513.Certificates.IntervalOps

/-! A proof-producing real-expression interval checker. Reciprocal and square
root nodes carry proposed enclosure witnesses. Their real semantics ignore
these witnesses; the checker verifies them with proved integer conditions.
No successful certificate can assume its own analytic enclosure. -/

namespace Erdos513.Certificates.IntervalKernel

inductive RExpr where
  | input : ℕ → RExpr
  | integer : ℤ → RExpr
  | add : RExpr → RExpr → RExpr
  | neg : RExpr → RExpr
  | mul : RExpr → RExpr → RExpr
  | pow : RExpr → ℕ → RExpr
  | inv : RExpr → RE → RExpr
  | sqrt : RExpr → RE → RExpr

noncomputable def RExpr.eval (env : ℕ → ℝ) : RExpr → ℝ
  | .input i => env i
  | .integer n => n
  | .add a b => a.eval env + b.eval env
  | .neg a => -a.eval env
  | .mul a b => a.eval env * b.eval env
  | .pow a n => a.eval env ^ n
  | .inv a _ => 1/a.eval env
  | .sqrt a _ => Real.sqrt (a.eval env)

def RExpr.check (E : ℕ) (inputs : ℕ → RE) : RExpr → Option RE
  | .input i => some (inputs i)
  | .integer n => some (RE.ofInt E n)
  | .add a b => do
      let aa ← a.check E inputs
      let bb ← b.check E inputs
      pure (aa.add bb)
  | .neg a => do
      let aa ← a.check E inputs
      pure aa.neg
  | .mul a b => do
      let aa ← a.check E inputs
      let bb ← b.check E inputs
      pure (RE.mul E aa bb)
  | .pow a n => do
      let aa ← a.check E inputs
      pure (aa.pow E n)
  | .inv a witness => do
      let aa ← a.check E inputs
      if aa.invCheck E witness then some witness else none
  | .sqrt a witness => do
      let aa ← a.check E inputs
      if aa.sqrtCheck E witness then some witness else none

theorem RExpr.check_sound (E : ℕ) (inputs : ℕ → RE) (env : ℕ → ℝ)
    (hinput : ∀ i, (inputs i).Encl E (env i)) (e : RExpr) (out : RE)
    (hcheck : e.check E inputs = some out) : out.Encl E (e.eval env) := by
  induction e generalizing out with
  | input i =>
    simp only [RExpr.check,Option.some.injEq] at hcheck
    subst out
    exact hinput i
  | integer n =>
    simp only [RExpr.check,Option.some.injEq] at hcheck
    subst out
    exact RE.ofInt_encl E n
  | add a b iha ihb =>
    cases ha : a.check E inputs with
    | none => simp [RExpr.check,ha] at hcheck
    | some aa =>
      cases hb : b.check E inputs with
      | none => simp [RExpr.check,ha,hb] at hcheck
      | some bb =>
        simp [RExpr.check,ha,hb] at hcheck
        subst out
        exact RE.add_encl E aa bb (a.eval env) (b.eval env) (iha aa ha) (ihb bb hb)
  | neg a ih =>
    cases ha : a.check E inputs with
    | none => simp [RExpr.check,ha] at hcheck
    | some aa =>
      simp [RExpr.check,ha] at hcheck
      subst out
      exact RE.neg_encl E aa (a.eval env) (ih aa ha)
  | mul a b iha ihb =>
    cases ha : a.check E inputs with
    | none => simp [RExpr.check,ha] at hcheck
    | some aa =>
      cases hb : b.check E inputs with
      | none => simp [RExpr.check,ha,hb] at hcheck
      | some bb =>
        simp [RExpr.check,ha,hb] at hcheck
        subst out
        exact RE.mul_encl E aa bb (a.eval env) (b.eval env) (iha aa ha) (ihb bb hb)
  | pow a n ih =>
    cases ha : a.check E inputs with
    | none => simp [RExpr.check,ha] at hcheck
    | some aa =>
      simp [RExpr.check,ha] at hcheck
      subst out
      exact RE.pow_encl E aa (a.eval env) (ih aa ha) n
  | inv a witness ih =>
    cases ha : a.check E inputs with
    | none => simp [RExpr.check,ha] at hcheck
    | some aa =>
      by_cases hc : aa.invCheck E witness = true
      · simp [RExpr.check,ha,hc] at hcheck
        subst out
        exact RE.invCheck_sound E aa witness (a.eval env) (ih aa ha) hc
      · simp [RExpr.check,ha,hc] at hcheck
  | sqrt a witness ih =>
    cases ha : a.check E inputs with
    | none => simp [RExpr.check,ha] at hcheck
    | some aa =>
      by_cases hc : aa.sqrtCheck E witness = true
      · simp [RExpr.check,ha,hc] at hcheck
        subst out
        exact RE.sqrtCheck_sound E aa witness (a.eval env) (ih aa ha) hc
      · simp [RExpr.check,ha,hc] at hcheck

theorem RExpr.positive_of_check (E : ℕ) (inputs : ℕ → RE) (env : ℕ → ℝ)
    (hinput : ∀ i, (inputs i).Encl E (env i)) (e : RExpr) (out : RE)
    (hcheck : e.check E inputs = some out) (hpositive : 0 < out.lower) :
    0 < e.eval env := by
  have h := (RE.encl_iff_scaled E out (e.eval env)).mp
    (RExpr.check_sound E inputs env hinput e out hcheck)
  have hpos : (0:ℝ)<out.lower := by exact_mod_cast hpositive
  have hscale : (0:ℝ)<2^E := by positivity
  nlinarith [h.1]

end Erdos513.Certificates.IntervalKernel
