/-
Derived from Tejasvi Singh Tomar, maximum-term-bound, tag v4,
commit 2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1.
Source: https://github.com/tejasvi/maximum-term-bound
License: Apache-2.0; see vendor/maximum-term-bound/LICENSE.
Modification (24 November 2026): imports use the local Erdos513.Tomar prefix.
The mathematical declarations and proofs are otherwise unchanged at this stage.
-/
/-
The window bound (Lemmas 2.2 and 2.5 of the paper) in the dual form used by the proof:
for an entire `f`, `r > 0`, integer frequencies `k_j` and weights `τ_j`,
`|Σ_j c_{k_j}(r) τ_j| ≤ M(r) ‖Σ_j τ_j e^{-i k_j θ}‖₁`, where `c_k(r) = a_k r^k` for `k ≥ 0` and
`c_k(r) = 0` for `k < 0`.
-/
import Erdos513.Tomar.Cauchy

namespace Mt51a

open Complex MeasureTheory Filter Metric intervalIntegral
open scoped Real NNReal

/-- The coefficients `c_k(r)` on the whole of `ℤ`. -/
noncomputable def cc (f : ℂ → ℂ) (r : ℝ) (k : ℤ) : ℂ :=
  if 0 ≤ k then coeff f k.toNat * (r : ℂ) ^ k.toNat else 0

/-- Negative Fourier coefficients of `θ ↦ f(r e^{iθ})` vanish for entire `f`. -/
theorem integral_mul_exp_pos_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r)
    (m : ℕ) (hm : 1 ≤ m) :
    ∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 r θ) * Complex.exp ((m : ℂ) * θ * I) = 0 := by
  have hd : Differentiable ℂ (fun z : ℂ => z ^ (m - 1) * f z) :=
    (differentiable_id.pow (m - 1)).mul hf
  have h0 := circleIntegral_eq_zero_of_differentiable_on_off_countable (E := ℂ)
    (f := fun z : ℂ => z ^ (m - 1) * f z) (c := 0) (R := r) (s := ∅) hr.le Set.countable_empty
    hd.continuous.continuousOn (fun z _ => hd z)
  rw [circleIntegral] at h0
  simp only [deriv_circleMap, smul_eq_mul] at h0
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpt : ∀ θ : ℝ, circleMap 0 r θ * I * (circleMap 0 r θ ^ (m - 1) * f (circleMap 0 r θ)) =
      (I * (r : ℂ) ^ m) * (f (circleMap 0 r θ) * Complex.exp ((m : ℂ) * θ * I)) := by
    intro θ
    have hc : circleMap 0 r θ = r * Complex.exp (θ * I) := by simp [circleMap]
    rw [hc]
    have he : Complex.exp ((m : ℂ) * θ * I) = Complex.exp (θ * I) ^ m := by
      rw [← Complex.exp_nat_mul]; ring_nf
    rw [he]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  simp_rw [hpt] at h0
  rw [intervalIntegral.integral_const_mul] at h0
  have hne : I * (r : ℂ) ^ m ≠ 0 := mul_ne_zero I_ne_zero (pow_ne_zero _ hr0)
  exact (mul_eq_zero.mp h0).resolve_left hne

/-- `c_k(r) = (1/2π) ∫_0^{2π} f(r e^{iθ}) e^{-ikθ} dθ` for every `k ∈ ℤ`. -/
theorem cc_eq_integral {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r) (k : ℤ) :
    cc f r k = ((2 * π)⁻¹ : ℝ) * ∫ θ in (0 : ℝ)..2 * π,
      f (circleMap 0 r θ) * Complex.exp (-(k : ℂ) * θ * I) := by
  unfold cc
  split_ifs with hk
  · rw [coeff_mul_pow_eq_integral hf hr]
    have hkc : ((k.toNat : ℕ) : ℂ) = (k : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hk
    simp only [hkc]
  · have hk' : 1 ≤ (-k).toNat := by omega
    have h := integral_mul_exp_pos_eq_zero hf hr (-k).toNat hk'
    have hcast : (((-k).toNat : ℕ) : ℂ) = -(k : ℂ) := by
      have : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hcast] at h
    rw [h, mul_zero]

/-- `|f(r e^{iθ})| ≤ M(r)`. -/
theorem norm_le_maxModulus {f : ℂ → ℂ} (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖f (circleMap 0 r θ)‖ ≤ maxModulus f r := by
  unfold maxModulus
  apply le_csSup
  · exact ((isCompact_sphere (0 : ℂ) r).image (continuous_norm.comp hf)).bddAbove
  · exact ⟨circleMap 0 r θ, circleMap_mem_sphere 0 hr θ, rfl⟩

/-- The window bound in dual form (Lemma 2.2 with Lemma 2.5). -/
theorem norm_sum_cc_mul_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r) {n : ℕ}
    (k : Fin n → ℤ) (τ : Fin n → ℂ) :
    ‖∑ j, cc f r (k j) * τ j‖ ≤
      maxModulus f r * l1 (fun θ => ∑ j, τ j * Complex.exp (-(k j : ℂ) * θ * I)) := by
  set g : ℝ → ℂ := fun θ => f (circleMap 0 r θ) with hg
  set T : ℝ → ℂ := fun θ => ∑ j, τ j * Complex.exp (-(k j : ℂ) * θ * I) with hT
  have hgc : Continuous g := hf.continuous.comp (continuous_circleMap 0 r)
  have hTc : Continuous T := by
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hsum : ∑ j, cc f r (k j) * τ j =
      ((2 * π)⁻¹ : ℝ) * ∫ θ in (0 : ℝ)..2 * π, g θ * T θ := by
    simp_rw [cc_eq_integral hf hr, hg, hT, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc, ← intervalIntegral.integral_mul_const]
      congr 1
      congr 1
      funext θ
      ring
    · intro j _
      apply Continuous.intervalIntegrable
      exact hgc.mul (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))
  rw [hsum, norm_mul]
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  have hb : ‖∫ θ in (0 : ℝ)..2 * π, g θ * T θ‖ ≤ ∫ θ in (0 : ℝ)..2 * π, maxModulus f r * ‖T θ‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm h2pi).trans ?_
    apply intervalIntegral.integral_mono_on h2pi
    · exact (hgc.mul hTc).norm.intervalIntegrable _ _
    · exact (continuous_const.mul hTc.norm).intervalIntegrable _ _
    · intro θ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_le_maxModulus hf.continuous hr.le θ) (norm_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hb
  unfold l1
  have hpos : ‖(((2 * π)⁻¹ : ℝ) : ℂ)‖ = (2 * π)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hpos]
  calc (2 * π)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * π, g θ * T θ‖
      ≤ (2 * π)⁻¹ * (maxModulus f r * ∫ θ in (0 : ℝ)..2 * π, ‖T θ‖) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = maxModulus f r * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖T θ‖) := by ring

end Mt51a
