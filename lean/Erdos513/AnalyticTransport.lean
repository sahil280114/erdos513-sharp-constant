/-
Finite Fourier duality and normalized coefficient transport for Erdős 513.

Uses the actual Taylor coefficients and entire functions from Tomar's attributed
development. No finite-dimensional comparison hypothesis is assumed here.
-/
import Erdos513.AnalyticBasic
import Erdos513.Tomar.Equal

namespace Erdos513.Analytic

open Complex MeasureTheory intervalIntegral
open scoped Real

/-- Normalization by a genuine nonzero coefficient at the radius in question. -/
noncomputable def normalizedCoefficient (f : ℂ → ℂ) (r : ℝ) (γ : ℂ) (k : ℤ) : ℂ :=
  Mt51a.cc f r k / γ

theorem l1_nonneg (T : ℝ → ℂ) : 0 ≤ Mt51a.l1 T := by
  unfold Mt51a.l1
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg (by positivity)
  intro x hx
  exact norm_nonneg _

theorem cc_ne_zero_of_isMax {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) {n : ℕ}
    (hn : Mt51a.IsMax f r n) : Mt51a.cc f r (n : ℤ) ≠ 0 := by
  apply norm_pos_iff.mp
  rw [Mt51a.norm_cc_natCast hr.le]
  exact Mt51a.term_pos hr hn.1

theorem norm_cc_eq_maxTerm_of_isMax {f : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r) {n : ℕ}
    (hn : Mt51a.IsMax f r n) : ‖Mt51a.cc f r (n : ℤ)‖ = Mt51a.maxTerm f r := by
  rw [Mt51a.norm_cc_natCast hr, Mt51a.maxTerm_eq_of_isMax hn]

theorem normalizedCoefficient_self {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) {n : ℕ}
    (hn : Mt51a.IsMax f r n) :
    normalizedCoefficient f r (Mt51a.cc f r (n : ℤ)) (n : ℤ) = 1 := by
  exact div_self (cc_ne_zero_of_isMax hr hn)

theorem norm_normalizedCoefficient_le_one {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : Mt51a.IsMax f r n) (k : ℤ) :
    ‖normalizedCoefficient f r (Mt51a.cc f r (n : ℤ)) k‖ ≤ 1 := by
  unfold normalizedCoefficient
  rw [norm_div]
  apply (div_le_one (norm_pos_iff.mpr (cc_ne_zero_of_isMax hr hn))).2
  rw [Mt51a.norm_cc_natCast hr.le]
  exact Mt51a.norm_cc_le hr.le hn k

/-- Normalized arbitrary finite Fourier windows satisfy the actual circle-norm cap. -/
theorem normalized_window_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) {γ : ℂ} (hγ : γ ≠ 0) {C : ℝ}
    (hcap : Mt51a.maxModulus f r ≤ C * ‖γ‖) {N : ℕ}
    (k : Fin N → ℤ) (τ : Fin N → ℂ) :
    ‖∑ j, normalizedCoefficient f r γ (k j) * τ j‖ ≤
      C * Mt51a.l1 (fun θ => ∑ j, τ j * Complex.exp (-(k j : ℂ) * θ * I)) := by
  have hs : (∑ j, normalizedCoefficient f r γ (k j) * τ j) =
      (∑ j, Mt51a.cc f r (k j) * τ j) / γ := by
    simp only [normalizedCoefficient, div_mul_eq_mul_div, Finset.sum_div]
  rw [hs, norm_div]
  have hw := Mt51a.norm_sum_cc_mul_le hf hr k τ
  have hγn : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  calc
    ‖∑ j, Mt51a.cc f r (k j) * τ j‖ / ‖γ‖ ≤
        (Mt51a.maxModulus f r *
          Mt51a.l1 (fun θ => ∑ j, τ j * Complex.exp (-(k j : ℂ) * θ * I))) / ‖γ‖ :=
      div_le_div_of_nonneg_right hw hγn.le
    _ = (Mt51a.maxModulus f r / ‖γ‖) *
          Mt51a.l1 (fun θ => ∑ j, τ j * Complex.exp (-(k j : ℂ) * θ * I)) := by ring
    _ ≤ C * Mt51a.l1 (fun θ => ∑ j, τ j * Complex.exp (-(k j : ℂ) * θ * I)) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hγn).2 hcap) (l1_nonneg _)

/-- The genuine three-knot Fourier inequality underlying a finite comparison test. -/
theorem three_knot_window_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (r : Fin 3 → ℝ) (hr : ∀ i, 0 < r i) (γ : Fin 3 → ℂ)
    (hγ : ∀ i, γ i ≠ 0) {C : ℝ}
    (hcap : ∀ i, Mt51a.maxModulus f (r i) ≤ C * ‖γ i‖)
    {N : ℕ} (k : Fin N → ℤ) (τ : Fin 3 → Fin N → ℂ) :
    (∑ i, ∑ j, normalizedCoefficient f (r i) (γ i) (k j) * τ i j).re ≤
      C * ∑ i, Mt51a.l1
        (fun θ => ∑ j, τ i j * Complex.exp (-(k j : ℂ) * θ * I)) := by
  rw [Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact (Complex.re_le_norm _).trans
    (normalized_window_bound hf (hr i) (hγ i) (hcap i) k (τ i))

/-- Coefficients at two radii are related by the exact monomial transport factor. -/
theorem normalizedCoefficient_transport {f : ℂ → ℂ} {r₀ r₁ : ℝ}
    (hr₀ : r₀ ≠ 0) {γ₀ γ₁ : ℂ} (hγ₀ : γ₀ ≠ 0) (hγ₁ : γ₁ ≠ 0) (k : ℤ) :
    normalizedCoefficient f r₁ γ₁ k =
      normalizedCoefficient f r₀ γ₀ k * ((r₁ / r₀ : ℝ) : ℂ) ^ k.toNat * γ₀ / γ₁ := by
  unfold normalizedCoefficient
  rw [Mt51a.cc_scale hr₀ k]
  field_simp

end Erdos513.Analytic
