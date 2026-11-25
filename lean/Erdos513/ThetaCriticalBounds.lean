/-
The upper numerical enclosure for every genuine critical theta candidate.
The complete periodic comparison tests the already verified rational
Section3 example, so this bound needs neither root existence nor an
angular-maximum hypothesis.

Source constants and comparison: Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1. Formal consequence prepared with AI assistance.
-/
import Erdos513.PeriodicComparison
import Erdos513.UniformBaseCap

namespace Erdos513.ThetaCriticalBounds

open CurvatureMeanTest

/-- A constant test curvature in the permitted disk has some profile value
at least the active value of a genuine critical candidate. -/
theorem exists_constant_profile_norm_ge {q t y : ℝ} {z : ℂ}
    (hbox : Target.parameterBox q t y) (hc : Target.criticalEquations q t y)
    (hz : ‖z-(q:ℂ)*Theta.arc t‖ ≤ ScalarComparison.epsilon) :
    ∃ x : ℝ, Theta.activeNorm q t ≤ ‖baseProfile z x‖ := by
  let v : ZMod 1 → ℂ := fun _ => z-(q:ℂ)*Theta.arc t
  obtain ⟨k,x,hx⟩ := PeriodicComparison.exists_profile_norm_ge hbox hc
    (v:=v) (fun _ => hz)
  refine ⟨x, ?_⟩
  simpa [fullProfile,v,constant_cyclicProfile] using hx

/-- The strict upper endpoint in the main theorem holds for every actual
critical triple in the source box. -/
theorem activeNorm_lt_rational {q t y : ℝ}
    (hbox : Target.parameterBox q t y) (hc : Target.criticalEquations q t y) :
    Theta.activeNorm q t < (170917143/100000000:ℝ) := by
  have hd := UniformBaseCap.curvature_distance_bound hbox.1 hbox.2.1
  have hz : ‖UniformBaseCap.referenceCurvature-(q:ℂ)*Theta.arc t‖ ≤
      ScalarComparison.epsilon := by
    rw [norm_sub_rev]
    exact hd.trans (by norm_num [ScalarComparison.epsilon])
  obtain ⟨x,hx⟩ := exists_constant_profile_norm_ge hbox hc hz
  convert hx.trans_lt (UniformBaseCap.reference_profile_bound x) using 1 <;> norm_num

end Erdos513.ThetaCriticalBounds
