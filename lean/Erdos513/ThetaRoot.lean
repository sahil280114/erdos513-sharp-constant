/-
The actual validated theta critical root. Genuine infinite-series derivatives,
kernel-checked rational residual/Jacobian certificates, and Banach contraction
are combined here. No numerical hypothesis or root-existence premise remains.
Source mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance.
-/
import Erdos513.ThetaNewtonAnalytic
import Erdos513.Certificates.ThetaNewtonInfinite
import Erdos513.ThetaCriticalAttainer

namespace Erdos513.ThetaRoot

noncomputable section

open Filter Certificates.ThetaNewton ThetaNewtonFormulas

/-- Existence and uniqueness of a genuine zero of the original infinite
residual in the rational Newton box. -/
theorem existsUnique_actualResidual_root :
    ∃! x : Fin 3 → ℝ, InBox x ∧ actualResidual x = 0 := by
  exact ValidatedMatrix.existsUnique_root_fin_three radius_pos.le
    ThetaNewtonAnalytic.hasFDerivAt_actualResidual_inBox actual_residual_bound
    actual_jacobian_bound kappa_lt_one contraction_room

def criticalPoint : Fin 3 → ℝ := Classical.choose existsUnique_actualResidual_root

theorem criticalPoint_spec : InBox criticalPoint ∧ actualResidual criticalPoint = 0 :=
  (Classical.choose_spec existsUnique_actualResidual_root).1

theorem criticalPoint_inBox : InBox criticalPoint := criticalPoint_spec.1

theorem criticalPoint_parameterBox :
    Target.parameterBox (criticalPoint 0) (criticalPoint 1) (criticalPoint 2) :=
  inBox_parameterBox criticalPoint_inBox

theorem criticalPoint_criticalEquations :
    Target.criticalEquations (criticalPoint 0) (criticalPoint 1) (criticalPoint 2) :=
  (ThetaNewtonAnalytic.actualResidual_eq_zero_iff_inBox criticalPoint_inBox).mp criticalPoint_spec.2

theorem criticalPoint_activeNorm_bounds :
    (170917142/100000000:ℝ) < Theta.activeNorm (criticalPoint 0) (criticalPoint 1) ∧
      Theta.activeNorm (criticalPoint 0) (criticalPoint 1) < (170917143/100000000:ℝ) := by
  have h := actual_squared_value_bounds criticalPoint criticalPoint_inBox
  exact activeNorm_bounds_of_squaredValue_bounds h.1 h.2

/-- The root is unique throughout the much larger source parameter box,
using the separately proved angular shape and periodic rigidity theorem. -/
theorem criticalPoint_unique {q t y : ℝ}
    (hbox : Target.parameterBox q t y) (hc : Target.criticalEquations q t y) :
    q=criticalPoint 0 ∧ t=criticalPoint 1 ∧ y=criticalPoint 2 :=
  ThetaAngularShape.actual_critical_triples_unique hbox hc
    criticalPoint_parameterBox criticalPoint_criticalEquations

theorem existsUnique_critical_triple_parameterBox :
    ∃! x : Fin 3 → ℝ,
      Target.parameterBox (x 0) (x 1) (x 2) ∧ Target.criticalEquations (x 0) (x 1) (x 2) := by
  refine ⟨criticalPoint,⟨criticalPoint_parameterBox,criticalPoint_criticalEquations⟩,?_⟩
  intro z hz
  have h := criticalPoint_unique hz.1 hz.2
  ext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem exists_critical_triple_with_bounds :
    ∃ q t y : ℝ, Target.parameterBox q t y ∧ Target.criticalEquations q t y ∧
      (170917142/100000000:ℝ) < Theta.activeNorm q t ∧
      Theta.activeNorm q t < (170917143/100000000:ℝ) :=
  ⟨criticalPoint 0,criticalPoint 1,criticalPoint 2,criticalPoint_parameterBox,
    criticalPoint_criticalEquations,criticalPoint_activeNorm_bounds⟩

theorem criticalPoint_entire_isTranscendental :
    Mt51a.IsTranscendentalEntire (Theta.entire (criticalPoint 0) (criticalPoint 1)) :=
  ThetaCriticalAttainer.entire_isTranscendental criticalPoint_parameterBox

theorem criticalPoint_inv_activeNorm_le_B :
    (Theta.activeNorm (criticalPoint 0) (criticalPoint 1))⁻¹ ≤ Mt51a.B :=
  ThetaCriticalAttainer.inv_activeNorm_le_B criticalPoint_parameterBox criticalPoint_criticalEquations

theorem criticalPoint_liminf_ratio :
    liminf (fun r : ℝ =>
      Mt51a.maxTerm (Theta.entire (criticalPoint 0) (criticalPoint 1)) r /
        Mt51a.maxModulus (Theta.entire (criticalPoint 0) (criticalPoint 1)) r)
      atTop = (Theta.activeNorm (criticalPoint 0) (criticalPoint 1))⁻¹ :=
  ThetaCriticalAttainer.liminf_ratio_eq_inv_activeNorm
    criticalPoint_parameterBox criticalPoint_criticalEquations

/-- An unconditional critical triple, strict norm enclosure, and actual
transcendental entire function attaining its reciprocal limit inferior.
The global upper bound for B is the separate remaining comparison. -/
theorem exists_critical_triple_with_entire :
    ∃ q t y : ℝ,
      Target.parameterBox q t y ∧ Target.criticalEquations q t y ∧
      (∀ q' t' y' : ℝ, Target.parameterBox q' t' y' → Target.criticalEquations q' t' y' →
        q'=q ∧ t'=t ∧ y'=y) ∧
      (170917142/100000000:ℝ) < Theta.activeNorm q t ∧
      Theta.activeNorm q t < (170917143/100000000:ℝ) ∧
      Mt51a.IsTranscendentalEntire (Theta.entire q t) ∧
      (Theta.activeNorm q t)⁻¹ ≤ Mt51a.B ∧
      liminf (fun r : ℝ =>
        Mt51a.maxTerm (Theta.entire q t) r/Mt51a.maxModulus (Theta.entire q t) r)
        atTop = (Theta.activeNorm q t)⁻¹ := by
  refine ⟨criticalPoint 0,criticalPoint 1,criticalPoint 2,criticalPoint_parameterBox,
    criticalPoint_criticalEquations,?_,criticalPoint_activeNorm_bounds.1,
    criticalPoint_activeNorm_bounds.2,criticalPoint_entire_isTranscendental,
    criticalPoint_inv_activeNorm_le_B,criticalPoint_liminf_ratio⟩
  intro q t y hbox hc
  exact criticalPoint_unique hbox hc

end
end Erdos513.ThetaRoot
