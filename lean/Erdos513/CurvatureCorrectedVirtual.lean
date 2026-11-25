/- Sector corrections at every strong virtual depth, for the remaining
arithmetic windows and adjacent-pair argument in Section 11.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticSectorCorrection
import Erdos513.CurvatureProductSectors
import Erdos513.CurvatureVirtualTwo

namespace Erdos513.CurvatureCorrectedVirtual
open CurvatureProfiles CurvatureSymmetric CurvatureProductSectors
open CurvatureReflection CurvatureRadial CurvatureKnotTransport
open ArithmeticSectorSupport
noncomputable section

theorem mean_norm_le_linearMajorant {w : Curvatures} {m R : ℝ} {l r : ℂ}
    (hm : 0≤m) (hR : 0<R) (hlo : ∀ j,m≤‖w j‖) (hhi : boundedBy w R)
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hw : ∀ j,InSector l r (w j))
    (k : ℤ) (n : ℕ) (hn : 1≤n)
    (hcross : ∀ j : ℕ,1≤j → j≤Theta.triangular n → 0<cross (l^j) (r^j)) :
    (‖negativeProduct w (k-1) n‖/R^Theta.triangular n+
      ‖positiveProduct w k n‖/R^Theta.triangular n)/2≤
      linearMajorant (l^Theta.triangular n) (r^Theta.triangular n)
        (normalizedOutward w k R n) := by
  have hp := positive_scaled_sector hm hR hlo hhi hl hr hw k n hcross
  have hneg := negative_scaled_sector hm hR hlo hhi hl hr hw (k-1) n hcross
  have hlu : ‖l^Theta.triangular n‖=1 := by simp [norm_pow,hl]
  have hru : ‖r^Theta.triangular n‖=1 := by simp [norm_pow,hr]
  have hc := hcross (Theta.triangular n) (hn.trans (Theta.le_triangular n)) le_rfl
  have h0 := norm_le_linearMajorant hlu hru hc hneg.2.2
  have h1 := norm_le_linearMajorant hlu hru hc hp.2.2
  rw [norm_scale hR] at h0 h1
  rw [normalizedOutward_mean]
  have he (a b : ℂ) : (a+b)/2=((1/2:ℝ):ℂ)*(a+b) := by push_cast; ring
  rw [he,linearMajorant_real_mul,linearMajorant_add]
  linarith

/-- The correction is the exact outward coefficient of the reflected profile.
The only extra depth condition is the source inequality R^(n+1)≤m^n. -/
theorem norm_virtualSymmetric_le_corrected {w : Curvatures} {m R C : ℝ} {l r : ℂ}
    (hm : 0<m) (hR : 0<R) (hR1 : R<1)
    (hlo : ∀ j,m≤‖w j‖) (hhi : boundedBy w R)
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hw : ∀ j,InSector l r (w j))
    (hcap : ∀ j x, ‖profile w j x‖≤C) (k : ℤ) (n : ℕ) (hn : 1≤n)
    (hcross : ∀ j : ℕ,1≤j → j≤Theta.triangular n → 0<cross (l^j) (r^j))
    (hdepth : R^(n+1)≤m^n) {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1) :
    ‖virtualSymmetric w k ξ R (n+1) z‖≤
      C*linearMajorant (l^Theta.triangular n) (r^Theta.triangular n)
        (normalizedOutward w k R n) := by
  have hC : 0≤C := (norm_nonneg (profile w 0 0)).trans (hcap 0 0)
  have he : ‖ξ⁻¹*z‖=1 := by simp [norm_inv,hξ,hz]
  have h0 := norm_virtualLeft_le_product hR hR1 hhi hm hlo hcap n (k-1) hdepth he
  have h1 := norm_virtualLeft_le_product hR hR1 (bounded_reflect hhi) hm
    (fun j => hlo (-j-1)) (profile_cap_reflect hcap) n (-k) hdepth he
  rw [negativeProduct_reflect,neg_neg] at h1
  have hb : ‖virtualSymmetric w k ξ R (n+1) z‖≤
      C*((‖negativeProduct w (k-1) n‖/R^Theta.triangular n+
        ‖positiveProduct w k n‖/R^Theta.triangular n)/2) := by
    rw [virtualSymmetric_eq_mean,norm_div,Complex.norm_ofNat]
    have hh := norm_add_le (virtualLeft w (k-1) R (n+1) (ξ⁻¹*z))
      (virtualLeft (reflect w) (-k) R (n+1) (ξ⁻¹*z))
    apply (div_le_div_of_nonneg_right (hh.trans (add_le_add h0 h1))
      (by norm_num : (0:ℝ)≤2)).trans_eq
    ring
  exact hb.trans (mul_le_mul_of_nonneg_left
    (mean_norm_le_linearMajorant hm.le hR hlo hhi hl hr hw k n hn hcross) hC)

end
end Erdos513.CurvatureCorrectedVirtual
