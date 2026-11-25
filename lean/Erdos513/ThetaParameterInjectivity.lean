/-
Injectivity of the actual curvature coordinates used in the theta target.
The radius is positive, and the rational arc parameter is real.
-/
import Erdos513.ActiveGradients

namespace Erdos513.Theta

theorem one_sub_arc_re_pos (t : ℝ) : 0 < 1-(arc t).re := by
  have hd : 0 < (1+t^2:ℝ) := by positivity
  have he : 1-(arc t).re = 2/(1+t^2) := by
    unfold arc
    dsimp only
    field_simp [hd.ne']
    ring
  rw [he]
  positivity

theorem arc_parameter_identity (t : ℝ) : (1-(arc t).re)*t = (arc t).im := by
  have hd : (1+t^2:ℝ) ≠ 0 := ne_of_gt (by positivity)
  unfold arc
  dsimp only
  field_simp [hd]
  ring

theorem arc_injective : Function.Injective arc := by
  intro s t h
  have hs := arc_parameter_identity s
  rw [h] at hs
  have ht := arc_parameter_identity t
  exact mul_left_cancel₀ (one_sub_arc_re_pos t).ne' (hs.trans ht.symm)

theorem curvature_parameters_injective {q t q' t' : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (h : (q:ℂ)*arc t=(q':ℂ)*arc t') : q=q' ∧ t=t' := by
  have hn := congrArg norm h
  simp only [norm_mul,norm_arc,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hq,abs_of_pos hq'] at hn
  refine ⟨hn,?_⟩
  rw [hn] at h
  apply arc_injective
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hq'.ne') h

end Erdos513.Theta
