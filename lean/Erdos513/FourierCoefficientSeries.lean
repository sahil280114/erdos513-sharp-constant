/-
Fourier coefficients of genuinely absolutely and uniformly convergent
character series. This supports the Bessel/localization steps for actual
bilateral profiles, without assigning formal coefficients by definition.
Prepared with AI assistance.
-/
import Erdos513.PlateauFourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Erdos513.FourierCoefficientSeries

open Complex MeasureTheory intervalIntegral PlateauFourier Fejer
open scoped Real BigOperators

noncomputable section

def series (c : ℕ → ℂ) (σ : ℕ → ℤ) (θ : ℝ) : ℂ :=
  ∑' n, c n*character (σ n) θ

theorem summable_terms {c : ℕ → ℂ} (hc : Summable (fun n => ‖c n‖))
    (σ : ℕ → ℤ) (θ : ℝ) : Summable (fun n => c n*character (σ n) θ) := by
  apply hc.of_norm_bounded
  intro n
  simp [norm_mul]

theorem continuous_series {c : ℕ → ℂ} (hc : Summable (fun n => ‖c n‖))
    (σ : ℕ → ℤ) : Continuous (series c σ) := by
  apply continuous_tsum (fun n => continuous_const.mul (continuous_character (σ n))) hc
  intro n θ
  simp [norm_mul]

theorem integral_character_series {c : ℕ → ℂ} (hc : Summable (fun n => ‖c n‖))
    (σ : ℕ → ℤ) (j : ℤ) :
    (∫ θ in (0:ℝ)..2*π, ∑' n, character (-j) θ*(c n*character (σ n) θ))=
      ∑' n, ∫ θ in (0:ℝ)..2*π, character (-j) θ*(c n*character (σ n) θ) := by
  let F (n : ℕ) (θ : ℝ) := character (-j) θ*(c n*character (σ n) θ)
  have hi (n : ℕ) : Integrable (F n) (volume.restrict (Set.Ioc (0:ℝ) (2*π))) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
    exact ((continuous_character (-j)).mul
      (continuous_const.mul (continuous_character (σ n)))).intervalIntegrable _ _
  have he (n : ℕ) : (∫ θ in Set.Ioc (0:ℝ) (2*π), ‖F n θ‖)=2*π*‖c n‖ := by
    rw [← intervalIntegral.integral_of_le (by positivity)]
    simp [F,norm_mul]
  have hs : Summable (fun n => ∫ θ in Set.Ioc (0:ℝ) (2*π), ‖F n θ‖) := by
    simp_rw [he]
    exact hc.mul_left (2*π)
  have hh := (MeasureTheory.integral_tsum_of_summable_integral_norm hi hs).symm
  simpa only [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π),F] using hh

theorem coefficient_series {c : ℕ → ℂ} (hc : Summable (fun n => ‖c n‖))
    (σ : ℕ → ℤ) (j : ℤ) :
    coeff (series c σ) j=∑' n, if σ n=j then c n else 0 := by
  rw [coeff_eq_integral]
  unfold series
  simp_rw [← tsum_mul_left]
  rw [integral_character_series hc]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have he : (fun θ : ℝ => character (-j) θ*(c n*character (σ n) θ))=
      fun θ => c n*character (σ n-j) θ := by
    funext θ
    rw [show σ n-j=(-j)+σ n by omega,character_add]
    ring
  rw [he,intervalIntegral.integral_const_mul,integral_character]
  by_cases h : σ n=j
  · simp only [h,sub_self,ite_true]
    have hπ : (π:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  · have hh : σ n-j≠0 := sub_ne_zero.mpr h
    simp [h,hh]

theorem coefficient_series_at {c : ℕ → ℂ} (hc : Summable (fun n => ‖c n‖))
    {σ : ℕ → ℤ} (hσ : Function.Injective σ) (n : ℕ) :
    coeff (series c σ) (σ n)=c n := by
  rw [coefficient_series hc]
  rw [tsum_eq_single n]
  · simp
  · intro m hm
    exact if_neg (fun h => hm (hσ h))

theorem coefficient_series_outside {c : ℕ → ℂ} (hc : Summable (fun n => ‖c n‖))
    (σ : ℕ → ℤ) (j : ℤ) (hj : ∀ n, σ n≠j) :
    coeff (series c σ) j=0 := by
  rw [coefficient_series hc]
  simp [hj]

theorem coeff_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (j : ℤ) :
    coeff (fun θ => f θ+g θ) j=coeff f j+coeff g j := by
  have hi : IntervalIntegrable (fun θ => character (-j) θ*f θ) volume 0 (2*π) :=
    ((continuous_character (-j)).mul hf).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun θ => character (-j) θ*g θ) volume 0 (2*π) :=
    ((continuous_character (-j)).mul hg).intervalIntegrable _ _
  simp only [coeff_eq_integral,mul_add]
  rw [intervalIntegral.integral_add hi hj]
  ring

end
end Erdos513.FourierCoefficientSeries
