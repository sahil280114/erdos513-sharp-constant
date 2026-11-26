/- Weighted Cauchy--Schwarz for the weighted Hilbert-space bound of Section
9.1: for a positive continuous weight `ω` and continuous `X`, `T`,
`|⟨X·T⟩|²≤⟨ω|X|²⟩⟨|T|²/ω⟩`, obtained from the expansion of `⟨ω|X-s·conj(T)/ω|²⟩≥0`.
The same expansion gives the orthogonal projection used for the known
coefficient. Also: Fourier coefficients of finite character sums, and
coefficients of a conjugate.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 9.1.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.PeakWeightedEnergy
import Erdos513.PeakWeightedGramCoeff
import Mathlib.Algebra.QuadraticDiscriminant

namespace Erdos513.PeakWeighted
open Complex MeasureTheory PlateauFourier PlateauBoundaryOperations
open scoped Real
noncomputable section

theorem mean_add {F H : ℝ → ℝ} (hF : Continuous F) (hH : Continuous H) :
    mean (fun θ => F θ+H θ)=mean F+mean H := by
  unfold mean
  rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _) (hH.intervalIntegrable _ _)]
  ring

theorem mean_sub {F H : ℝ → ℝ} (hF : Continuous F) (hH : Continuous H) :
    mean (fun θ => F θ-H θ)=mean F-mean H := by
  unfold mean
  rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hH.intervalIntegrable _ _)]
  ring

theorem mean_const_mul (c : ℝ) (F : ℝ → ℝ) : mean (fun θ => c*F θ)=c*mean F := by
  unfold mean
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Expansion of the weighted square. -/
theorem weighted_expand {ω : ℝ → ℝ} (hω : Continuous ω) (hpos : ∀ θ, 0<ω θ) {X T : ℝ → ℂ}
    (hX : Continuous X) (hT : Continuous T) (s : ℂ) :
    mean (fun θ => ω θ*‖X θ-s*(((ω θ)⁻¹:ℝ):ℂ)*star (T θ)‖^2)=
      mean (fun θ => ω θ*‖X θ‖^2)-2*(star s*coeff (fun θ => X θ*T θ) 0).re+
        ‖s‖^2*mean (fun θ => (ω θ)⁻¹*‖T θ‖^2) := by
  have hinv : Continuous (fun θ => (ω θ)⁻¹) := hω.inv₀ (fun θ => (hpos θ).ne')
  have hXT : Continuous (fun θ => star s*(X θ*T θ)) := continuous_const.mul (hX.mul hT)
  have hpt : ∀ θ, ω θ*‖X θ-s*(((ω θ)⁻¹:ℝ):ℂ)*star (T θ)‖^2=
      ω θ*‖X θ‖^2-2*(star s*(X θ*T θ)).re+‖s‖^2*((ω θ)⁻¹*‖T θ‖^2) := by
    intro θ
    have hw := (hpos θ).ne'
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.star_def,
      Complex.conj_re,Complex.conj_im]
    field_simp
    ring
  have hc1 : Continuous (fun θ => ω θ*‖X θ‖^2) := hω.mul (hX.norm.pow 2)
  have hc2 : Continuous (fun θ => (star s*(X θ*T θ)).re) := Complex.continuous_re.comp hXT
  have hc3 : Continuous (fun θ => (ω θ)⁻¹*‖T θ‖^2) := hinv.mul (hT.norm.pow 2)
  have hc2' : Continuous (fun θ => 2*(star s*(X θ*T θ)).re) := continuous_const.mul hc2
  have hc3' : Continuous (fun θ => ‖s‖^2*((ω θ)⁻¹*‖T θ‖^2)) := continuous_const.mul hc3
  have hc12 : Continuous (fun θ => ω θ*‖X θ‖^2-2*(star s*(X θ*T θ)).re) := hc1.sub hc2'
  simp only [hpt]
  rw [mean_add hc12 hc3',mean_sub hc1 hc2',mean_const_mul,mean_const_mul,
    mean_re_eq_coeff_zero hXT,coeff_const_mul]

/-- A positive-semidefinite quadratic in a complex parameter gives
Cauchy--Schwarz. -/
theorem cauchy_of_quadratic {A Cc : ℝ} {b : ℂ} (hA0 : 0≤A) (hC0 : 0≤Cc)
    (h : ∀ s : ℂ, 0≤A-2*(star s*b).re+‖s‖^2*Cc) : ‖b‖^2≤A*Cc := by
  have key : ∀ t : ℝ, 0≤‖b‖^2*Cc*(t*t)+(-(2*‖b‖^2))*t+A := by
    intro t
    have h0 := h ((t:ℂ)*b)
    have e1 : (star ((t:ℂ)*b)*b).re=t*‖b‖^2 := by
      simp only [Complex.star_def,map_mul,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,
        Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sq_norm,
        Complex.normSq_apply]
      ring
    have e2 : ‖(t:ℂ)*b‖^2=t^2*‖b‖^2 := by
      rw [norm_mul,Complex.norm_real,mul_pow,Real.norm_eq_abs,sq_abs]
    rw [e1,e2] at h0
    nlinarith [h0]
  have hd := discrim_le_zero key
  unfold discrim at hd
  have hn0 : 0≤‖b‖^2 := sq_nonneg _
  rcases eq_or_lt_of_le hn0 with hz|hp
  · rw [←hz]
    exact mul_nonneg hA0 hC0
  · have h2 : ‖b‖^2*‖b‖^2≤‖b‖^2*(A*Cc) := by nlinarith [hd]
    exact le_of_mul_le_mul_left h2 hp

/-- **Weighted Cauchy--Schwarz.** -/
theorem weighted_cauchy {ω : ℝ → ℝ} (hω : Continuous ω) (hpos : ∀ θ, 0<ω θ) {X T : ℝ → ℂ}
    (hX : Continuous X) (hT : Continuous T) :
    ‖coeff (fun θ => X θ*T θ) 0‖^2≤
      mean (fun θ => ω θ*‖X θ‖^2)*mean (fun θ => (ω θ)⁻¹*‖T θ‖^2) := by
  refine cauchy_of_quadratic
    (mean_nonneg (fun θ => mul_nonneg (hpos θ).le (sq_nonneg _)))
    (mean_nonneg (fun θ => mul_nonneg (inv_nonneg.mpr (hpos θ).le) (sq_nonneg _)))
    (fun s => ?_)
  have h := weighted_expand hω hpos hX hT s
  have h0 : 0≤mean (fun θ => ω θ*‖X θ-s*(((ω θ)⁻¹:ℝ):ℂ)*star (T θ)‖^2) :=
    mean_nonneg (fun θ => mul_nonneg (hpos θ).le (sq_nonneg _))
  rw [h] at h0
  exact h0

/-- Fourier coefficients of a finite sum of characters times a function. -/
theorem coeff_sum_character_mul {F : ℝ → ℂ} (hF : Continuous F) (a : ℕ → ℂ) (m : ℕ → ℤ)
    (k : ℤ) (N : ℕ) :
    coeff (fun θ => ∑ j ∈ Finset.range N, a j*(Fejer.character (m j) θ*F θ)) k=
      ∑ j ∈ Finset.range N, a j*coeff F (k-m j) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    have h := coeff_const_mul F 0 k
    simpa using h
  | succ N ih =>
    have hc1 : Continuous
        (fun θ => ∑ j ∈ Finset.range N, a j*(Fejer.character (m j) θ*F θ)) :=
      continuous_finsetSum _
        (fun j _ => continuous_const.mul ((Fejer.continuous_character _).mul hF))
    have hc2 : Continuous (fun θ => a N*(Fejer.character (m N) θ*F θ)) :=
      continuous_const.mul ((Fejer.continuous_character _).mul hF)
    simp only [Finset.sum_range_succ]
    rw [coeff_add hc1 hc2,ih,coeff_const_mul,coeff_character_mul]

/-- Fourier coefficients of the conjugate. -/
theorem coeff_star {F : ℝ → ℂ} (k : ℤ) :
    coeff (fun θ => star (F θ)) k=star (coeff F (-k)) := by
  have hle : (0:ℝ)≤2*π := by positivity
  rw [coeff_eq_integral,coeff_eq_integral,neg_neg,intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle,star_mul',Complex.star_def,
    Complex.conj_ofReal,←integral_conj]
  congr 2
  funext θ
  rw [map_mul,←Complex.star_def,MixedFourier.star_character]

/-- The mean of the dilated inverse weight is `g₀`. -/
theorem mean_W_inv_dilate {D : ℕ} (hD : 0<D) : mean (fun θ => (W ((D:ℝ)*θ))⁻¹)=g0 := by
  unfold mean g0
  exact mean_dilate continuous_W_inv (fun φ => by simp only [periodic_W φ]) hD

end
end Erdos513.PeakWeighted
