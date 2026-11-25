/-
The explicit disk geometry at the beginning of Section12 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
The prior localization of arbitrary profiles into this disk remains separate.
-/
import Erdos513.RawSpectral
import Erdos513.ScalarComparison

namespace Erdos513.LocalizationGeometry

noncomputable section

def center : ℂ := ⟨-191206/10^6,204897/10^6⟩
def midpoint : ℂ := (1121/4000:ℂ)*Theta.arc (43461/100000)

theorem normSq_arc_sub (s t : ℝ) :
    Complex.normSq (Theta.arc s-Theta.arc t) =
      4*(s-t)^2/((1+s^2)*(1+t^2)) := by
  have hs : (1+s^2:ℝ) ≠ 0 := ne_of_gt (by positivity)
  have ht : (1+t^2:ℝ) ≠ 0 := ne_of_gt (by positivity)
  rw [Complex.normSq_apply]
  simp only [Theta.arc,Complex.sub_re,Complex.sub_im]
  field_simp [hs,ht]
  ring

/-- A uniform Lipschitz bound for the rational unit-circle parametrization. -/
theorem norm_arc_sub_le (s t : ℝ) : ‖Theta.arc s-Theta.arc t‖ ≤ 2*|s-t| := by
  have hd : 0 < (1+s^2)*(1+t^2) := by positivity
  have hd1 : 1 ≤ (1+s^2)*(1+t^2) := by nlinarith [sq_nonneg s,sq_nonneg t,sq_nonneg (s*t)]
  have hsq : Complex.normSq (Theta.arc s-Theta.arc t) ≤ 4*(s-t)^2 := by
    rw [normSq_arc_sub]
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_le_mul_of_nonneg_left hd1 (sq_nonneg (s-t))]
  rw [Complex.normSq_eq_norm_sq] at hsq
  have hn := norm_nonneg (Theta.arc s-Theta.arc t)
  have ha := abs_nonneg (s-t)
  nlinarith [sq_abs (s-t)]

theorem norm_center_lt : ‖center‖ < (281/1000:ℝ) := by
  have h : Complex.normSq center < (281/1000:ℝ)^2 := by norm_num [center,Complex.normSq_apply]
  rw [Complex.normSq_eq_norm_sq] at h
  have hn := norm_nonneg center
  nlinarith

theorem norm_midpoint_sub_center_lt : ‖midpoint-center‖ < (1/100000:ℝ) := by
  have h : Complex.normSq (midpoint-center) < (1/100000:ℝ)^2 := by
    norm_num [midpoint,center,Theta.arc,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.div_re,Complex.div_im]
  rw [Complex.normSq_eq_norm_sq] at h
  have hn := norm_nonneg (midpoint-center)
  nlinarith

theorem norm_curvature_sub_midpoint_le {q t : ℝ}
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ)) :
    ‖(q:ℂ)*Theta.arc t-midpoint‖ ≤ (42331/200000000:ℝ) := by
  have hqabs : |q-(1121/4000:ℝ)| ≤ (15/100000:ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith [hq.1,hq.2]
  have htabs : |t-(43461/100000:ℝ)| ≤ (11/100000:ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith [ht.1,ht.2]
  have heq : (q:ℂ)*Theta.arc t-midpoint =
      ((q-(1121/4000:ℝ):ℝ):ℂ)*Theta.arc t+
      (1121/4000:ℂ)*(Theta.arc t-Theta.arc (43461/100000)) := by
    unfold midpoint
    push_cast
    ring
  rw [heq]
  calc
    _ ≤ ‖((q-(1121/4000:ℝ):ℝ):ℂ)*Theta.arc t‖+
        ‖(1121/4000:ℂ)*(Theta.arc t-Theta.arc (43461/100000))‖ := norm_add_le _ _
    _ = |q-(1121/4000:ℝ)|+(1121/4000:ℝ)*‖Theta.arc t-Theta.arc (43461/100000)‖ := by
      simp only [norm_mul,Theta.norm_arc,Complex.norm_real,Real.norm_eq_abs,mul_one]
      norm_num
    _ ≤ (15/100000:ℝ)+(1121/4000:ℝ)*(2*(11/100000:ℝ)) := by
      have hnorm := norm_arc_sub_le t (43461/100000)
      have h := mul_le_mul_of_nonneg_left hnorm (by norm_num : (0:ℝ)≤1121/4000)
      linarith
    _ = _ := by norm_num

theorem norm_curvature_sub_center_lt {q t : ℝ}
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ)) :
    ‖(q:ℂ)*Theta.arc t-center‖ < (1/4000:ℝ) := by
  have h := dist_triangle ((q:ℂ)*Theta.arc t) midpoint center
  simp only [dist_eq_norm] at h
  have h1 := norm_curvature_sub_midpoint_le hq ht
  have h2 := norm_midpoint_sub_center_lt
  linarith

/-- The source's localized disk gives both endpoint hypotheses required by
the proved product-remainder estimates. -/
theorem localized_disk_bounds {z : ℂ} {q t : ℝ}
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (hz : ‖z-center‖ ≤ (1/40:ℝ)) :
    ‖z‖ < SpectralTail.radius ∧ ‖z-(q:ℂ)*Theta.arc t‖ < ScalarComparison.epsilon := by
  constructor
  · have h : ‖z‖ ≤ ‖z-center‖+‖center‖ := by
      simpa using norm_add_le (z-center) center
    have hc := norm_center_lt
    unfold SpectralTail.radius
    linarith
  · have h := dist_triangle z center ((q:ℂ)*Theta.arc t)
    simp only [dist_eq_norm,norm_sub_rev center] at h
    have hc := norm_curvature_sub_center_lt hq ht
    unfold ScalarComparison.epsilon
    linarith

end
end Erdos513.LocalizationGeometry
