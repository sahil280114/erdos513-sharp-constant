/-
The actual second angular derivative of the constant-curvature profile and
its certified truncation error, for Section12 of the sharp maximum-term paper.
Source mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
-/
import Erdos513.RawCurvatureDerivative

namespace Erdos513.RawSecondDerivative

open scoped BigOperators
open RawSpectralAnalytic

noncomputable section

def hSecondTerm (w : ℂ) (y : ℝ) (n : ℕ) : ℂ :=
  w^Theta.triangular n*((-2*(frequency n)^2*SpectralPolynomials.cosTerm n y:ℝ):ℂ)

def hSecond (w : ℂ) (y : ℝ) : ℂ := ∑' n : ℕ, hSecondTerm w y n

def finiteHSecond (w : ℂ) (y : ℝ) : ℂ := ∑ n ∈ Finset.range 9, hSecondTerm w y n

def hSecondError (w : ℂ) (y : ℝ) : ℂ := hSecond w y-finiteHSecond w y

theorem norm_hSecondTerm_le {w : ℂ} {y : ℝ} (hw : ‖w‖ ≤ SpectralTail.radius)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    ‖hSecondTerm w y n‖ ≤ SpectralTail.majorant n := by
  have ha : |(-2:ℝ)| ≤ 2*((n:ℝ)+1)^6 := by simpa using coefficient_two_bound n
  have h := norm_power_mul_le n 0 (by omega) hw
    (coefficient_bound n 2 (by omega) ha (SpectralPolynomials.abs_cosTerm_le_one n hy))
  simpa [hSecondTerm] using h

theorem summable_hSecondTerms {w : ℂ} {y : ℝ} (hw : ‖w‖ ≤ SpectralTail.radius)
    (hy : y ∈ Set.Icc (0:ℝ) 1) : Summable (hSecondTerm w y) :=
  summable_majorant.of_norm_bounded (norm_hSecondTerm_le hw hy)

theorem norm_hSecondError_lt {w : ℂ} {y : ℝ} (hw : ‖w‖ ≤ SpectralTail.radius)
    (hy : y ∈ Set.Icc (0:ℝ) 1) : ‖hSecondError w y‖ < (1/10^12:ℝ) := by
  have hsum := (summable_hSecondTerms hw hy).sum_add_tsum_nat_add 9
  have heq : hSecondError w y = ∑' n : ℕ, hSecondTerm w y (n+9) := by
    unfold hSecondError hSecond finiteHSecond
    rw [← hsum]
    ring
  rw [heq]
  exact (tsum_of_norm_bounded SpectralTail.summable_majorant_shift.hasSum
    (fun n => norm_hSecondTerm_le hw hy (n+9))).trans_lt SpectralTail.majorant_tail_lt

theorem hSecondError_coordinates {w : ℂ} {y : ℝ} (hw : ‖w‖ ≤ SpectralTail.radius)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |(hSecondError w y).re| < (1/10^12:ℝ) ∧ |(hSecondError w y).im| < (1/10^12:ℝ) := by
  have h := norm_hSecondError_lt hw hy
  exact ⟨(Complex.abs_re_le_norm _).trans_lt h,(Complex.abs_im_le_norm _).trans_lt h⟩

theorem hSecond_eq_finite_add_error (w : ℂ) (y : ℝ) :
    hSecond w y = finiteHSecond w y+hSecondError w y := by unfold hSecondError; ring

theorem coefficient_frequency_bound (n : ℕ) :
    |2*frequency n| ≤ 2*((n:ℝ)+1)^6 := by
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hf : 0 ≤ frequency n := by unfold frequency; positivity
  have h2 : frequency n ≤ ((n:ℝ)+1)^2 := by unfold frequency; nlinarith [sq_nonneg (n:ℝ)]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg hf]
  exact mul_le_mul_of_nonneg_left
    (h2.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by norm_num)

theorem profile_hasDerivAt {w : ℂ} (hw : ‖w‖ ≤ SpectralTail.radius) (k : ℤ) (x : ℝ) :
    HasDerivAt (CurvatureProfiles.profile (fun _ => w) k)
      (-sineSeries w 0 (fun n => 2*frequency n) x) x := by
  have h := hasDerivAt_cosineSeries 0 (by omega) hw coefficient_two_bound x
  rw [cosineSeries_eq_profile w k] at h
  convert h using 1
  rw [sineSeries,← tsum_neg]
  apply tsum_congr
  intro n
  simp only [sineTerm,cosineDerivative]
  push_cast
  ring

theorem profile_deriv {w : ℂ} (hw : ‖w‖ ≤ SpectralTail.radius) (k : ℤ) :
    deriv (CurvatureProfiles.profile (fun _ => w) k) =
      fun x => -sineSeries w 0 (fun n => 2*frequency n) x := by
  funext x
  exact (profile_hasDerivAt hw k x).deriv

theorem profile_deriv_hasDerivAt {w : ℂ} (hw : ‖w‖ ≤ SpectralTail.radius)
    {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) (k : ℤ) :
    HasDerivAt (deriv (CurvatureProfiles.profile (fun _ => w) k))
      (hSecond w y) (Real.arccos (Real.sqrt y)) := by
  rw [profile_deriv hw k]
  have h := (hasDerivAt_sineSeries 0 (by omega) hw coefficient_frequency_bound
    (Real.arccos (Real.sqrt y))).neg
  convert h using 1
  rw [← tsum_neg]
  apply tsum_congr
  intro n
  simp only [hSecondTerm,sineDerivative,Nat.sub_zero,SpectralPolynomials.cosTerm_eq_cos n hy,frequency]
  push_cast
  ring

/-- Second derivative of a squared complex norm, obtained by differentiating
the real and imaginary components of the actual first derivative. -/
theorem second_deriv_normSq {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    {x : ℝ} {f' f'' : ℂ} (h0 : HasDerivAt f f' x)
    (h1 : HasDerivAt (deriv f) f'' x) :
    deriv (deriv (fun z => Complex.normSq (f z))) x =
      2*(star (f x)*f'').re+2*Complex.normSq f' := by
  have heq : deriv (fun z => Complex.normSq (f z)) =
      fun z => 2*((deriv f z).re*(f z).re+(deriv f z).im*(f z).im) := by
    funext z
    have h := (Theta.hasDerivAt_normSq_real (hf z).hasDerivAt).deriv
    simpa [Complex.mul_re,Complex.star_def] using h
  rw [heq]
  have hr0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h0
  have hi0 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h0
  have hr1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
  have hi1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h1
  have h := ((hr1.mul hr0).add (hi1.mul hi0)).const_mul 2
  change HasDerivAt
    (fun z => 2*((deriv f z).re*(f z).re+(deriv f z).im*(f z).im))
    (2*(f''.re*(f x).re+(deriv f x).re*f'.re+
      (f''.im*(f x).im+(deriv f x).im*f'.im))) x at h
  rw [h.deriv,h0.deriv]
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

/-- The complete second-derivative identity used in the interval window tests. -/
theorem squared_profile_second_derivative {w : ℂ} (hw : ‖w‖ ≤ SpectralTail.radius)
    (X : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) (k : ℤ) :
    deriv (deriv (fun x => Complex.normSq (CurvatureProfiles.profile (fun _ => w) k x)))
      (Real.arccos (Real.sqrt y)) =
      2*(star (RawSpectral.full .H w X y)*hSecond w y).re+
        2*Complex.normSq (RawSpectral.full .Hp w X y) := by
  have h := second_deriv_normSq (fun x => (profile_hasDerivAt hw k x).differentiableAt)
    (RawSpectralAnalytic.profile_hasDerivAt_rawHp hw X hy k)
    (profile_deriv_hasDerivAt hw hy k)
  rw [← RawSpectral.full_H_eq_profile w X hy k] at h
  exact h

end
end Erdos513.RawSecondDerivative
