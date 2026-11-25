/-
Derived from Tejasvi Singh Tomar, maximum-term-bound, tag v4,
commit 2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1.
Source: https://github.com/tejasvi/maximum-term-bound
License: Apache-2.0; see vendor/maximum-term-bound/LICENSE.
Modification (24 November 2026): imports use the local Erdos513.Tomar prefix.
The mathematical declarations and proofs are otherwise unchanged at this stage.
-/
/-
Cauchy's coefficient formula on a circle, and the window bound (Lemmas 2.2 and 2.5 of the paper)
in the dual form used by the proof.
-/
import Erdos513.Tomar.Hypotheses
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace Mt51a

open Complex MeasureTheory Filter Metric intervalIntegral
open scoped Real NNReal

/-- The coefficient of an entire function is given by the Cauchy power series on any circle. -/
theorem coeff_eq_cauchyPowerSeries {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ≥0} (hR : 0 < R)
    (k : ℕ) : coeff f k = cauchyPowerSeries f 0 R k (fun _ => 1) := by
  have hp := hf.hasFPowerSeriesOnBall 0 hR
  have h1 := hp.factorial_smul (1 : ℂ) k
  unfold coeff
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h1, nsmul_eq_mul]
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

/-- Cauchy's coefficient formula: `a_k r^k = (1/2π) ∫_0^{2π} f(r e^{iθ}) e^{-ikθ} dθ`. -/
theorem coeff_mul_pow_eq_integral {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r)
    (k : ℕ) :
    coeff f k * (r : ℂ) ^ k =
      ((2 * π)⁻¹ : ℝ) * ∫ θ in (0 : ℝ)..2 * π,
        f (circleMap 0 r θ) * Complex.exp (-(k : ℂ) * θ * I) := by
  set R : ℝ≥0 := ⟨r, hr.le⟩ with hRdef
  have hR : 0 < R := hr
  rw [coeff_eq_cauchyPowerSeries hf hR k, cauchyPowerSeries_apply]
  simp only [circleIntegral, deriv_circleMap, sub_zero, smul_eq_mul]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hI : (2 * (π : ℂ) * I) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this, I_ne_zero]
  have hpt : ∀ θ : ℝ,
      circleMap 0 (R : ℝ) θ * I * ((1 / circleMap 0 (R : ℝ) θ) ^ k * ((circleMap 0 (R : ℝ) θ)⁻¹ *
        f (circleMap 0 (R : ℝ) θ))) =
        I * ((r : ℂ)⁻¹ ^ k * (f (circleMap 0 r θ) * Complex.exp (-(k : ℂ) * θ * I))) := by
    intro θ
    have hc : circleMap 0 r θ = r * Complex.exp (θ * I) := by simp [circleMap]
    have hne : circleMap 0 r θ ≠ 0 := by
      rw [hc]; exact mul_ne_zero hr0 (Complex.exp_ne_zero _)
    have hR' : ((R : ℝ)) = r := rfl
    rw [hR', hc]
    have he : Complex.exp (-(k : ℂ) * θ * I) = (Complex.exp (θ * I))⁻¹ ^ k := by
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; ring_nf
    rw [he]
    field_simp
    simp only [one_div, mul_inv, mul_pow]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  push_cast
  field_simp
  rw [mul_comm, ← mul_assoc, ← mul_pow, mul_one_div_cancel hr0, one_pow, one_mul]

end Mt51a
