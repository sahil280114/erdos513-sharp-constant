/- Actual adjacent-pair virtual-circle caps, Section 11, Table K.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.CurvatureCorrectedVirtual

namespace Erdos513.ArithmeticPairCaps
open CurvatureProfiles CurvatureLaurent CurvatureRadial CurvatureReflection
open CurvatureKnotTransport CurvatureProductSectors
noncomputable section

/-- The left and right radial evaluations from the nine original K groups. -/
def left (w : Curvatures) (k : ℤ) (R x : ℝ) (d : ℕ) (z : ℂ) : ℂ :=
  (R:ℂ)^Theta.triangular d*laurent w k ((x:ℂ)*(R:ℂ)^d*z)
def right (w : Curvatures) (k : ℤ) (R y : ℝ) (d : ℕ) (z : ℂ) : ℂ :=
  (y:ℂ)*(R:ℂ)^(Theta.triangular d+d)*laurent w k (z/((y:ℂ)*(R:ℂ)^d))

theorem left_eq_virtual {w : Curvatures} {R x : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (hx : 0<x)
    (k : ℤ) (d : ℕ) {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : z≠0)
    (hu : w (k-1)=(x:ℂ)*ξ) :
    left w k R x d z=virtualLeft w (k-1) R d (z/ξ) := by
  have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  have hR0 : (R:ℂ)≠0 := by exact_mod_cast hR.ne'
  have hξ0 : ξ≠0 := norm_ne_zero_iff.mp (by rw [hξ]; norm_num)
  have hu0 : w (k-1)≠0 := by rw [hu]; exact mul_ne_zero hx0 hξ0
  rw [left,laurent_backward hR hR1 hw k hu0 (mul_ne_zero (mul_ne_zero hx0 (pow_ne_zero _ hR0)) hz),hu]
  have he : (x:ℂ)*(R:ℂ)^d*z/((x:ℂ)*ξ)=(R:ℂ)^d*(z/ξ) := by field_simp
  rw [he,virtualLeft,leftOriented]
  field_simp

theorem laurent_reflect {w : Curvatures} (k : ℤ) {z : ℂ} (hz : z≠0) :
    laurent (reflect w) (-k) z=z*laurent w k z⁻¹ := by
  have h := leftOriented_reflect w (-k) hz
  rw [neg_neg,leftOriented] at h
  exact (div_eq_iff hz).mp h |>.trans (mul_comm _ _)

theorem right_eq_reflected_left (w : Curvatures) (k : ℤ) {R y : ℝ}
    (hR : R≠0) (hy : y≠0) (d : ℕ) {z : ℂ} (hz : z≠0) :
    right w k R y d z=z*left (reflect w) (-k) R y d z⁻¹ := by
  have hR0 : (R:ℂ)≠0 := by exact_mod_cast hR
  have hy0 : (y:ℂ)≠0 := by exact_mod_cast hy
  rw [left,laurent_reflect k (mul_ne_zero (mul_ne_zero hy0 (pow_ne_zero _ hR0)) (inv_ne_zero hz))]
  have he : ((y:ℂ)*(R:ℂ)^d*z⁻¹)⁻¹=z/((y:ℂ)*(R:ℂ)^d) := by field_simp
  rw [he,right,pow_add]
  field_simp
  <;> ring

theorem norm_left_le {w : Curvatures} {R x C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (hx : 0<x)
    (hcap : ∀ k θ, ‖profile w k θ‖≤C) (k : ℤ) (d : ℕ)
    {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1) (hu : w (k-1)=(x:ℂ)*ξ) :
    ‖left w k R x d z‖≤C := by
  rw [left_eq_virtual hR hR1 hw hx k d hξ (norm_ne_zero_iff.mp (by rw [hz]; norm_num)) hu]
  exact norm_virtualLeft_le hR hR1 hw hcap (k-1) d (by simp [norm_div,hz,hξ])

theorem norm_right_le {w : Curvatures} {R y C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (hy : 0<y)
    (hcap : ∀ k θ, ‖profile w k θ‖≤C) (k : ℤ) (d : ℕ)
    {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1) (hv : w k=(y:ℂ)*ξ) :
    ‖right w k R y d z‖≤C := by
  rw [right_eq_reflected_left w k hR.ne' hy.ne' d
    (norm_ne_zero_iff.mp (by rw [hz]; norm_num)),norm_mul,hz,one_mul]
  exact norm_left_le hR hR1 (bounded_reflect hw) hy (profile_cap_reflect hcap) (-k) d
    hξ (by simp [norm_inv,hz]) (by simpa [reflect] using hv)

theorem norm_left_le_product {w : Curvatures} {R m x C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (hm : 0<m)
    (hlo : ∀ k,m≤‖w k‖) (hx : 0<x) (hcap : ∀ k θ, ‖profile w k θ‖≤C)
    (k : ℤ) (n : ℕ) (hdepth : R^(n+1)≤m^n)
    {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1) (hu : w (k-1)=(x:ℂ)*ξ) :
    ‖left w k R x (n+1) z‖≤C*‖scale R (Theta.triangular n) (negativeProduct w (k-1) n)‖ := by
  rw [left_eq_virtual hR hR1 hw hx k (n+1) hξ
    (norm_ne_zero_iff.mp (by rw [hz]; norm_num)) hu,norm_scale hR]
  exact norm_virtualLeft_le_product hR hR1 hw hm hlo hcap n (k-1) hdepth
    (by simp [norm_div,hz,hξ])

theorem norm_right_le_product {w : Curvatures} {R m y C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (hm : 0<m)
    (hlo : ∀ k,m≤‖w k‖) (hy : 0<y) (hcap : ∀ k θ, ‖profile w k θ‖≤C)
    (k : ℤ) (n : ℕ) (hdepth : R^(n+1)≤m^n)
    {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1) (hv : w k=(y:ℂ)*ξ) :
    ‖right w k R y (n+1) z‖≤C*‖scale R (Theta.triangular n) (positiveProduct w (k+1) n)‖ := by
  rw [right_eq_reflected_left w k hR.ne' hy.ne' (n+1)
    (norm_ne_zero_iff.mp (by rw [hz]; norm_num)),norm_mul,hz,one_mul]
  have h := norm_left_le_product hR hR1 (bounded_reflect hw) hm (fun j => hlo (-j-1))
    hy (profile_cap_reflect hcap) (-k) n hdepth hξ (z:=z⁻¹) (by simp [norm_inv,hz])
    (by simpa [reflect] using hv)
  simpa only [negativeProduct_reflect,neg_sub,neg_neg,sub_neg_eq_add,add_comm] using h

end
end Erdos513.ArithmeticPairCaps
