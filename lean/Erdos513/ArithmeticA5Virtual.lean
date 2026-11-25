/-
The corrected depth-two bound for the actual reflected bilateral profile.
Section 11/Table A5 of Howe--Huffman--Kohlmeyer--Kruer,
Hexagon 2611.00583v1. Prepared with AI assistance.
-/
import Erdos513.ArithmeticSectorCorrection
import Erdos513.CurvatureProductSectors
import Erdos513.ArithmeticA5

namespace Erdos513.ArithmeticA5Virtual
open CurvatureProfiles CurvatureSymmetric CurvatureProductSectors
open CurvatureReflection CurvatureRadial CurvatureVirtualTwo
open ArithmeticSectorSupport ArithmeticRows ArithmeticA5
noncomputable section

theorem normalizedOutward_one (w : Curvatures) (k : ℤ) :
    normalizedOutward w k radius 1=
      ((radius⁻¹:ℝ):ℂ)*((w (k-2)+w k)/2) := by
  simp [normalizedOutward,scale,outwardMean,Theta.triangular_eq,
    negativeProduct,positiveProduct,show k-1-1=k-2 by ring]

theorem norm_virtualSymmetric_two_le_slack {w : Curvatures} {C : ℝ}
    (hw : boundedBy w radius) (hcap : ∀ k θ, ‖profile w k θ‖≤C)
    (hlo : ∀ j, 1/10≤‖w j‖) (k : ℤ)
    {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1) :
    ‖virtualSymmetric w k ξ radius 2 z‖≤
      C*((‖w (k-2)‖+‖w k‖)/(2*radius)+slack) := by
  have he : ‖ξ⁻¹*z‖=1 := by simp [norm_inv,hξ,hz]
  have h0 := norm_virtual_two_source_slack hw hcap (k-1) (hlo _) he
  have h1 := norm_virtual_two_source_slack (bounded_reflect hw)
    (profile_cap_reflect hcap) (-k) (hlo _) he
  have hindex : reflect w (-k-1)=w k := by simp [reflect]
  rw [hindex] at h1
  rw [show k-1-1=k-2 by ring] at h0
  rw [virtualSymmetric_eq_mean,norm_div,Complex.norm_ofNat]
  have hh := norm_add_le (virtualLeft w (k-1) radius 2 (ξ⁻¹*z))
    (virtualLeft (reflect w) (-k) radius 2 (ξ⁻¹*z))
  apply (div_le_div_of_nonneg_right (hh.trans (add_le_add h0 h1))
    (by norm_num : (0:ℝ)≤2)).trans_eq
  dsimp [radius,ArithmeticA3.radius,slack]
  ring

theorem correction_majorizes_mean {w : Curvatures}
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (3/5) 1 ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (k : ℤ) :
    (‖w (k-2)‖+‖w k‖)/(2*radius)≤
      (normalizedOutward w k radius 1*correctionDirection).re := by
  let l := ArithmeticA4.leftRay 2
  let r := ArithmeticA4.rightRay 2
  have hl : ‖l‖=1 := by simp [l,ArithmeticA4.leftRay,norm_pow]
  have hr : ‖r‖=1 := by simp [r,ArithmeticA4.rightRay,norm_pow]
  have hc : 0<cross l r := by
    norm_num [l,r,ArithmeticA4.leftRay,ArithmeticA4.rightRay,cross_eq,chi,
      pow_succ,Complex.mul_re,Complex.mul_im]
  have hs : ∀ j,InSector l r (w j) := by
    simpa [l,r,ArithmeticA4.leftRay,ArithmeticA4.rightRay] using
      phase_window_sector (by norm_num : (0:ℝ)≤3/5) (by norm_num : (1:ℝ)≤1) hphase
  have h0 := norm_le_linearMajorant hl hr hc (hs (k-2))
  have h1 := norm_le_linearMajorant hl hr hc (hs k)
  have hid : (normalizedOutward w k radius 1*correctionDirection).re=
      (linearMajorant l r (w (k-2))+linearMajorant l r (w k))/(2*radius) := by
    change (normalizedOutward w k radius 1*(star (l+r)/(1+dot l r:ℝ))).re=_
    rw [←linearMajorant_eq_pair,normalizedOutward_one]
    rw [linearMajorant_real_mul]
    have he : (w (k-2)+w k)/2=((1/2:ℝ):ℂ)*(w (k-2)+w k) := by
      push_cast
      ring
    rw [he,linearMajorant_real_mul,linearMajorant_add]
    ring
  rw [hid]
  exact div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num [radius,ArithmeticA3.radius])

/-- The bound uses the original cap C, including when C is strictly below
the critical theta norm. Its correction is the actual outward coefficient. -/
theorem norm_virtualSymmetric_two_corrected {w : Curvatures} {C : ℝ}
    (hw : boundedBy w radius) (hcap : ∀ k θ, ‖profile w k θ‖≤C)
    (hlo : ∀ j,1/10≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (3/5) 1 ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (k : ℤ) {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1) :
    ‖virtualSymmetric w k ξ radius 2 z‖≤
      C*((normalizedOutward w k radius 1*correctionDirection).re+slack) := by
  have hC : 0≤C := (norm_nonneg (profile w 0 0)).trans (hcap 0 0)
  exact (norm_virtualSymmetric_two_le_slack hw hcap hlo k hξ hz).trans
    (mul_le_mul_of_nonneg_left (add_le_add (correction_majorizes_mean hphase k) le_rfl) hC)

theorem corrected_row_le_cap {w : Curvatures} {C : ℝ}
    (hw : boundedBy w radius) (hcap : ∀ k θ, ‖profile w k θ‖≤C)
    (hlo : ∀ j,1/10≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (3/5) 1 ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (k : ℤ) {ξ z η : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1) (hη : ‖η‖=1) :
    (star η*virtualSymmetric w k ξ radius 2 z).re-
      C*(normalizedOutward w k radius 1*correctionDirection).re+C*(1-slack)≤C := by
  have h := norm_virtualSymmetric_two_corrected hw hcap hlo hphase k hξ hz
  have hh := Complex.re_le_norm (star η*virtualSymmetric w k ξ radius 2 z)
  rw [norm_mul,norm_star,hη,one_mul] at hh
  nlinarith

end
end Erdos513.ArithmeticA5Virtual
