/- The exact depth-two correction after the A5 lower-radius bound.
Sections 11/A6--A8, Howe--Huffman--Kohlmeyer--Kruer,
Hexagon 2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticA5Virtual
import Erdos513.ArithmeticA6

namespace Erdos513.ArithmeticA6Virtual
open CurvatureProfiles CurvatureSymmetric CurvatureProductSectors
open CurvatureReflection CurvatureRadial CurvatureVirtualTwo
open ArithmeticSectorSupport ArithmeticRows ArithmeticA6
noncomputable section

theorem norm_virtualSymmetric_two_le {w : Curvatures} {C : ℝ}
    (hw : boundedBy w radius) (hcap : ∀ k θ, ‖profile w k θ‖≤C)
    (hlo : ∀ j,3/20≤‖w j‖) (k : ℤ)
    {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1) :
    ‖virtualSymmetric w k ξ radius 2 z‖≤
      C*((‖w (k-2)‖+‖w k‖)/(2*radius)) := by
  have hR : 0<radius := by norm_num [radius,ArithmeticA5.radius,ArithmeticA3.radius]
  have hR1 : radius<1 := by norm_num [radius,ArithmeticA5.radius,ArithmeticA3.radius]
  have he : ‖ξ⁻¹*z‖=1 := by simp [norm_inv,hξ,hz]
  have h0 := norm_virtual_two_le_slack (m := 3/20) (ε := 0) hR hR1 hw hcap
    (k-1) (hlo _) (by norm_num)
    (by norm_num [radius,ArithmeticA5.radius,ArithmeticA3.radius]) he
  have h1 := norm_virtual_two_le_slack (m := 3/20) (ε := 0) hR hR1
    (bounded_reflect hw) (profile_cap_reflect hcap) (-k) (hlo _)
    (by norm_num) (by norm_num [radius,ArithmeticA5.radius,ArithmeticA3.radius]) he
  have hindex : reflect w (-k-1)=w k := by simp [reflect]
  rw [hindex] at h1
  rw [show k-1-1=k-2 by ring] at h0
  rw [virtualSymmetric_eq_mean,norm_div,Complex.norm_ofNat]
  have hh := norm_add_le (virtualLeft w (k-1) radius 2 (ξ⁻¹*z))
    (virtualLeft (reflect w) (-k) radius 2 (ξ⁻¹*z))
  apply (div_le_div_of_nonneg_right (hh.trans (add_le_add h0 h1))
    (by norm_num : (0:ℝ)≤2)).trans_eq
  ring

theorem correction_majorizes_mean {w : Curvatures}
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (3/5) (19/25) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (k : ℤ) :
    (‖w (k-2)‖+‖w k‖)/(2*radius)≤
      (normalizedOutward w k radius 1*correctionDirection).re := by
  let l := leftRay 2
  let r := rightRay 2
  have hl : ‖l‖=1 := by simp [l,leftRay,norm_pow]
  have hr : ‖r‖=1 := by simp [r,rightRay,norm_pow]
  have hc : 0<cross l r := by
    norm_num [l,r,leftRay,rightRay,cross_eq,chi,pow_succ,Complex.mul_re,Complex.mul_im]
  have hs : ∀ j,InSector l r (w j) := by
    simpa [l,r,leftRay,rightRay] using
      phase_window_sector (by norm_num : (0:ℝ)≤3/5) (by norm_num : (19/25:ℝ)≤1) hphase
  have h0 := norm_le_linearMajorant hl hr hc (hs (k-2))
  have h1 := norm_le_linearMajorant hl hr hc (hs k)
  have hid : (normalizedOutward w k radius 1*correctionDirection).re=
      (linearMajorant l r (w (k-2))+linearMajorant l r (w k))/(2*radius) := by
    change (normalizedOutward w k radius 1*(star (l+r)/(1+dot l r:ℝ))).re=_
    rw [←linearMajorant_eq_pair]
    rw [show normalizedOutward w k radius 1=
      ((radius⁻¹:ℝ):ℂ)*((w (k-2)+w k)/2) from ArithmeticA5Virtual.normalizedOutward_one w k]
    rw [linearMajorant_real_mul]
    have he : (w (k-2)+w k)/2=((1/2:ℝ):ℂ)*(w (k-2)+w k) := by push_cast; ring
    rw [he,linearMajorant_real_mul,linearMajorant_add]
    ring
  rw [hid]
  exact div_le_div_of_nonneg_right (add_le_add h0 h1)
    (by norm_num [radius,ArithmeticA5.radius,ArithmeticA3.radius])

theorem corrected_row_le_cap {w : Curvatures} {C : ℝ}
    (hw : boundedBy w radius) (hcap : ∀ k θ, ‖profile w k θ‖≤C)
    (hlo : ∀ j,3/20≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (3/5) (19/25) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (k : ℤ) {ξ z η : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1) (hη : ‖η‖=1) :
    (star η*virtualSymmetric w k ξ radius 2 z).re-
      C*(normalizedOutward w k radius 1*correctionDirection).re+C≤C := by
  have hC : 0≤C := (norm_nonneg (profile w 0 0)).trans (hcap 0 0)
  have h := (norm_virtualSymmetric_two_le hw hcap hlo k hξ hz).trans
    (mul_le_mul_of_nonneg_left (correction_majorizes_mean hphase k) hC)
  have hh := Complex.re_le_norm (star η*virtualSymmetric w k ξ radius 2 z)
  rw [norm_mul,norm_star,hη,one_mul] at hh
  linarith

end
end Erdos513.ArithmeticA6Virtual
