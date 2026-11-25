/-
A uniform base-profile amplitude cap on the full optimal-parameter box.
The Section3 exact near-extremizer and the proved product variation budget
give this cap without assuming existence of an exact theta minimizer.
Based on Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
-/
import Erdos513.ActiveAngles
import Erdos513.LocalizationGeometry
import Erdos513.Certificates.Section3Infinite

namespace Erdos513.UniformBaseCap

open CurvatureMeanTest

noncomputable section

def referenceCurvature : ℂ :=
  (Certificates.Section3.q:ℂ)*Theta.arc (Certificates.Section3.t:ℝ)

theorem reference_q_box : (Certificates.Section3.q:ℝ) ∈
    Set.Icc (28010/100000:ℝ) (28040/100000:ℝ) := by
  norm_num [Certificates.Section3.q]

theorem reference_norm_le : ‖referenceCurvature‖ ≤ SpectralTail.radius :=
  RawSpectral.norm_curvature_le reference_q_box

theorem reference_close_center :
    ‖referenceCurvature-LocalizationGeometry.center‖ < (1/10^6:ℝ) := by
  have h : Complex.normSq (referenceCurvature-LocalizationGeometry.center) < (1/10^6:ℝ)^2 := by
    norm_num [referenceCurvature,LocalizationGeometry.center,Certificates.Section3.q,
      Certificates.Section3.t,Theta.arc,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.div_re,Complex.div_im]
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (referenceCurvature-LocalizationGeometry.center)]

theorem curvature_distance_bound {q t : ℝ}
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ)) :
    ‖(q:ℂ)*Theta.arc t-referenceCurvature‖ ≤ (251/10^6:ℝ) := by
  have h := dist_triangle ((q:ℂ)*Theta.arc t) LocalizationGeometry.center referenceCurvature
  simp only [dist_eq_norm,norm_sub_rev LocalizationGeometry.center] at h
  have hw := LocalizationGeometry.norm_curvature_sub_center_lt hq ht
  have hr := reference_close_center
  linarith

theorem reference_profile_bound (x : ℝ) :
    ‖baseProfile referenceCurvature x‖ < (170917143/10^8:ℝ) := by
  have h := Certificates.Section3.full_theta_squared_lt (Real.cos x^2)
    (Theta.cos_sq_mem x).1 (Theta.cos_sq_mem x).2
  rw [← ActiveAngles.normSq_baseProfile] at h
  rw [Complex.normSq_eq_norm_sq] at h
  change ‖baseProfile referenceCurvature x‖^2 < _ at h
  nlinarith [norm_nonneg (baseProfile referenceCurvature x)]

theorem constant_profile_lipschitz {w z : ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius) (hz : ‖z‖ ≤ SpectralTail.radius)
    (hzw : ‖z-w‖ ≤ e) (x : ℝ) :
    ‖baseProfile z x-baseProfile w x‖ ≤ e*(13/5) := by
  let v : ZMod 1 → ℂ := fun _ => z-w
  have hf : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius := by
    intro i
    simpa [v] using hz
  have hv : ∀ i, ‖v i‖ ≤ e := fun _ => hzw
  have h := (CurvatureVariations.actual_pointwise_variation_budgets he hw hf hv x (0:ZMod 1)).1
  simpa [CurvatureVariations.deviation,v,constant_cyclicProfile] using h

/-- The numerical amplitude bound used by every Taylor window is proved for
every base curvature in the full q,t box, without a minimizer hypothesis. -/
theorem actual_base_amplitude_bound {q t : ℝ}
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ)) (x : ℝ) :
    ‖baseProfile ((q:ℂ)*Theta.arc t) x‖ < ScalarComparison.amplitude := by
  have hr := reference_profile_bound x
  have hd := constant_profile_lipschitz (by norm_num : (0:ℝ) ≤ 251/10^6)
    reference_norm_le (RawSpectral.norm_curvature_le (t:=t) hq)
    (curvature_distance_bound hq ht) x
  have hn : ‖baseProfile ((q:ℂ)*Theta.arc t) x‖ ≤
      ‖baseProfile ((q:ℂ)*Theta.arc t) x-baseProfile referenceCurvature x‖+
        ‖baseProfile referenceCurvature x‖ := by
    simpa using norm_add_le
      (baseProfile ((q:ℂ)*Theta.arc t) x-baseProfile referenceCurvature x)
      (baseProfile referenceCurvature x)
  unfold ScalarComparison.amplitude
  linarith

end
end Erdos513.UniformBaseCap
