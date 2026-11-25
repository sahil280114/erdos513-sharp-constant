/-
Exact full target for Erdős513 / JSP-000411.

This file defines the proposition to prove. Defining a proposition does not prove
it. The final theorem must be added only after its mathematical dependencies have
been discharged; no placeholder theorem, extra axiom, or unproved certificate is
introduced here.
-/
import Erdos513.Theta
import Erdos513.Tomar.Statement

namespace Erdos513.Target

open Filter

def parameterBox (q t y : ℝ) : Prop :=
  q ∈ Set.Icc (28010 / 100000 : ℝ) (28040 / 100000) ∧
  t ∈ Set.Icc (43450 / 100000 : ℝ) (43472 / 100000) ∧
  y ∈ Set.Icc (633 / 1000 : ℝ) (643 / 1000)

def criticalEquations (q t y : ℝ) : Prop :=
  deriv (fun Y => Theta.squaredValue q t Y) y = 0 ∧
  Theta.squaredValue q t 1 = Theta.squaredValue q t y ∧
  deriv (fun Q => Theta.squaredValue Q t 1) q *
      deriv (fun T => Theta.squaredValue q T y) t =
    deriv (fun T => Theta.squaredValue q T 1) t *
      deriv (fun Q => Theta.squaredValue Q t y) q

/-- The complete sharp-value, uniqueness, and attainment assertion of Theorem1.1. -/
def SharpMaximumTermTheorem : Prop :=
  ∃ q t y : ℝ,
    parameterBox q t y ∧ criticalEquations q t y ∧
    (∀ q' t' y' : ℝ, parameterBox q' t' y' → criticalEquations q' t' y' →
      q' = q ∧ t' = t ∧ y' = y) ∧
    (170917142 / 100000000 : ℝ) < Theta.activeNorm q t ∧
    Theta.activeNorm q t < (170917143 / 100000000 : ℝ) ∧
    Mt51a.B = (Theta.activeNorm q t)⁻¹ ∧
    Mt51a.IsTranscendentalEntire (Theta.entire q t) ∧
    liminf (fun r : ℝ =>
      Mt51a.maxTerm (Theta.entire q t) r / Mt51a.maxModulus (Theta.entire q t) r)
      atTop = (Theta.activeNorm q t)⁻¹

end Erdos513.Target
