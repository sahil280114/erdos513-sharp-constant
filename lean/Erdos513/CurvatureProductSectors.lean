/- Actual normalized curvature products and their annular-sector support.
The reflected coefficient is the mean of the two actual outward products.
Section 11, Hexagon2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticSectorProducts
import Erdos513.CurvatureSymmetricNormalized

namespace Erdos513.CurvatureProductSectors
open CurvatureProfiles CurvatureSymmetric CurvatureSymmetricNormalized
open ArithmeticSectorSupport
noncomputable section

def scale (R : ℝ) (N : ℕ) (z : ℂ) : ℂ := (((R^N)⁻¹:ℝ):ℂ)*z
def normalizedOutward (w : Curvatures) (k : ℤ) (R : ℝ) (n : ℕ) : ℂ :=
  scale R (Theta.triangular n) (outwardMean w k n)

theorem norm_scale {R : ℝ} (hR : 0<R) (N : ℕ) (z : ℂ) :
    ‖scale R N z‖=‖z‖/R^N := by
  simp [scale,norm_mul,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hR.le N)),
    abs_of_pos hR,div_eq_mul_inv,mul_comm]

theorem inSector_scale {l r z : ℂ} {R : ℝ} (hR : 0≤R) (N : ℕ)
    (hz : InSector l r z) : InSector l r (scale R N z) :=
  inSector_mul hz (inv_nonneg.mpr (pow_nonneg hR N))

theorem norm_positiveProduct_ge {w : Curvatures} {m : ℝ} (hm : 0≤m)
    (hw : ∀ j, m≤‖w j‖) (k : ℤ) (n : ℕ) :
    m^Theta.triangular n≤‖positiveProduct w k n‖ := by
  calc
    _ = ∏ r∈Finset.range n,m^(n-r) := by rw [Finset.prod_pow_eq_pow_sum,sum_weights]
    _ ≤ ∏ r∈Finset.range n,‖w (k+(r:ℤ))‖^(n-r) := by
      apply Finset.prod_le_prod₀
      · intro r hr
        exact pow_nonneg hm _
      · intro r hr
        exact pow_le_pow_left₀ hm (hw _) _
    _ = _ := by simp [positiveProduct,norm_prod,norm_pow]

theorem norm_negativeProduct_ge {w : Curvatures} {m : ℝ} (hm : 0≤m)
    (hw : ∀ j, m≤‖w j‖) (k : ℤ) (n : ℕ) :
    m^Theta.triangular n≤‖negativeProduct w k n‖ := by
  have h := norm_positiveProduct_ge hm
    (w := CurvatureReflection.reflect w) (fun j => hw (-j-1)) (-k) n
  simpa only [CurvatureReflection.positiveProduct_reflect,neg_neg] using h

theorem positive_scaled_sector {w : Curvatures} {m R : ℝ} {l r : ℂ}
    (hm : 0≤m) (hR : 0<R) (hlo : ∀ j,m≤‖w j‖) (hhi : boundedBy w R)
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hw : ∀ j,InSector l r (w j)) (k : ℤ) (n : ℕ)
    (hcross : ∀ j : ℕ, 1≤j → j≤Theta.triangular n → 0<cross (l^j) (r^j)) :
    Sector ((m/R)^Theta.triangular n) (l^Theta.triangular n) (r^Theta.triangular n)
      (scale R (Theta.triangular n) (positiveProduct w k n)) := by
  refine ⟨?_,?_,inSector_scale hR.le _ (positiveProduct_sector hl hr hw k n hcross)⟩
  · rw [norm_scale hR,div_pow]
    exact div_le_div_of_nonneg_right (norm_positiveProduct_ge hm hlo k n) (pow_nonneg hR.le _)
  · rw [norm_scale hR]
    exact (div_le_one (pow_pos hR _)).mpr (norm_positiveProduct_le hR.le hhi k n)

theorem negative_scaled_sector {w : Curvatures} {m R : ℝ} {l r : ℂ}
    (hm : 0≤m) (hR : 0<R) (hlo : ∀ j,m≤‖w j‖) (hhi : boundedBy w R)
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hw : ∀ j,InSector l r (w j)) (k : ℤ) (n : ℕ)
    (hcross : ∀ j : ℕ, 1≤j → j≤Theta.triangular n → 0<cross (l^j) (r^j)) :
    Sector ((m/R)^Theta.triangular n) (l^Theta.triangular n) (r^Theta.triangular n)
      (scale R (Theta.triangular n) (negativeProduct w k n)) := by
  refine ⟨?_,?_,inSector_scale hR.le _ (negativeProduct_sector hl hr hw k n hcross)⟩
  · rw [norm_scale hR,div_pow]
    exact div_le_div_of_nonneg_right (norm_negativeProduct_ge hm hlo k n) (pow_nonneg hR.le _)
  · rw [norm_scale hR]
    exact (div_le_one (pow_pos hR _)).mpr (norm_negativeProduct_le hR.le hhi k n)

theorem normalizedOutward_mean (w : Curvatures) (k : ℤ) (R : ℝ) (n : ℕ) :
    normalizedOutward w k R n=
      (scale R (Theta.triangular n) (negativeProduct w (k-1) n)+
        scale R (Theta.triangular n) (positiveProduct w k n))/2 := by
  unfold normalizedOutward scale outwardMean
  ring

theorem normalizedOutward_support {w : Curvatures} {m R : ℝ} {l r : ℂ}
    (hm : 0≤m) (hR : 0<R) (hlo : ∀ j,m≤‖w j‖) (hhi : boundedBy w R)
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hw : ∀ j,InSector l r (w j)) (k : ℤ) (n : ℕ)
    (hn : 1≤n)
    (hcross : ∀ j : ℕ, 1≤j → j≤Theta.triangular n → 0<cross (l^j) (r^j)) (u : ℂ) :
    dot u (normalizedOutward w k R n)≤
      support ((m/R)^Theta.triangular n) (l^Theta.triangular n) (r^Theta.triangular n) u := by
  have hp := positive_scaled_sector hm hR hlo hhi hl hr hw k n hcross
  have hm' := negative_scaled_sector hm hR hlo hhi hl hr hw (k-1) n hcross
  have hunitl : ‖l^Theta.triangular n‖=1 := by simp [norm_pow,hl]
  have hunitr : ‖r^Theta.triangular n‖=1 := by simp [norm_pow,hr]
  have hc := hcross (Theta.triangular n) (hn.trans (Theta.le_triangular n)) le_rfl
  have h0 := point_le_support (u := u) hunitl hunitr hc hp
  have h1 := point_le_support (u := u) hunitl hunitr hc hm'
  have he : dot u (normalizedOutward w k R n)=
      (dot u (scale R (Theta.triangular n) (negativeProduct w (k-1) n))+
        dot u (scale R (Theta.triangular n) (positiveProduct w k n)))/2 := by
    rw [normalizedOutward_mean]
    simp [dot_eq,Complex.div_re,Complex.div_im]
    ring
  rw [he]
  linarith

theorem adverse_dot (D z : ℂ) : dot (-star D) z= -(z*D).re := by
  simp [dot_eq,Complex.mul_re]
  ring

theorem coefficient_normalized {w : Curvatures} {R : ℝ} (hR : R≠0)
    (k : ℤ) (ξ : ℂ) (n : ℕ) :
    coefficient w k R ξ n=(R:ℂ)^Theta.triangular (n-1)*normalizedOutward w k R n*ξ^(n+1) := by
  have hR' : (R:ℂ)≠0 := by exact_mod_cast hR
  simp only [coefficient,normalizedOutward,scale,Complex.ofReal_inv,Complex.ofReal_pow,
    triangular_pred_add n,pow_add]
  field_simp
  push_cast
  ring

theorem real_coefficient_pair_lower {w : Curvatures} {m R : ℝ} {l r : ℂ}
    (hm : 0≤m) (hR : 0<R) (hlo : ∀ j,m≤‖w j‖) (hhi : boundedBy w R)
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hw : ∀ j,InSector l r (w j))
    (k : ℤ) (n : ℕ) (hn : 1≤n)
    (hcross : ∀ j : ℕ, 1≤j → j≤Theta.triangular n → 0<cross (l^j) (r^j))
    (ξ D : ℂ) :
    -(R^Theta.triangular (n-1)*
      support ((m/R)^Theta.triangular n) (l^Theta.triangular n) (r^Theta.triangular n)
        (-star (ξ^(n+1)*D)))≤(coefficient w k R ξ n*D).re := by
  have h := normalizedOutward_support hm hR hlo hhi hl hr hw k n hn hcross
    (-star (ξ^(n+1)*D))
  rw [adverse_dot] at h
  have he : (coefficient w k R ξ n*D).re=
      R^Theta.triangular (n-1)*(normalizedOutward w k R n*(ξ^(n+1)*D)).re := by
    calc
      _ = (((R^Theta.triangular (n-1):ℝ):ℂ)*
          (normalizedOutward w k R n*(ξ^(n+1)*D))).re := by
        congr 1
        rw [coefficient_normalized hR.ne']
        push_cast
        ring
      _ = _ := by simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [he]
  have hh := mul_le_mul_of_nonneg_left h (pow_nonneg hR.le (Theta.triangular (n-1)))
  nlinarith

theorem phase_window_sector {w : Curvatures} {a b : ℝ}
    (ha : 0≤a) (hb : b≤1)
    (hw : ∀ j, ∃ t : ℝ, t∈Set.Icc a b ∧
      w j=(‖w j‖:ℂ)*(ArithmeticRows.chi t)^2) :
    ∀ j, InSector ((ArithmeticRows.chi a)^2) ((ArithmeticRows.chi b)^2) (w j) := by
  intro j
  obtain ⟨t,ht,he⟩ := hw j
  rw [he]
  exact inSector_mul (chi_square_inSector ha hb ht) (norm_nonneg _)

end
end Erdos513.CurvatureProductSectors
