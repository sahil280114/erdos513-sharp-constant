/-
Derived from Tejasvi Singh Tomar, maximum-term-bound, tag v4,
commit 2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1.
Source: https://github.com/tejasvi/maximum-term-bound
License: Apache-2.0; see vendor/maximum-term-bound/LICENSE.
Modification (24 November 2026): imports use the local Erdos513.Tomar prefix.
The mathematical declarations and proofs are otherwise unchanged at this stage.
-/
/-
From the strong form (`FrequentlyClaim`) to the paper's statements: `liminf μ/M ≤ 0.63005` and
`B ≤ 0.63005`. Uses Cauchy's inequality `μ(r) ≤ M(r)` and `M(r) > 0`, so that `0 ≤ μ/M ≤ 1`.
-/
import Erdos513.Tomar.Events

namespace Mt51a

open Complex Filter Metric Set
open scoped Real

variable {f : ℂ → ℂ}

theorem l1_exp (k : ℤ) : l1 (fun θ : ℝ => ∑ _j : Fin 1, (1 : ℂ) * Complex.exp (-(k : ℂ) * θ * I)) = 1 := by
  unfold l1
  have h : ∀ θ : ℝ, ‖∑ _j : Fin 1, (1 : ℂ) * Complex.exp (-(k : ℂ) * θ * I)‖ = 1 := by
    intro θ
    rw [Fin.sum_univ_one, one_mul, Complex.norm_exp]
    simp
  simp_rw [h]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  have : (0 : ℝ) < 2 * π := by positivity
  field_simp

/-- Cauchy's inequality `|a_k| r^k ≤ M(r)`. -/
theorem term_le_maxModulus (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    term f r k ≤ maxModulus f r := by
  have h := norm_sum_cc_mul_le hf hr (fun _ : Fin 1 => (k : ℤ)) (fun _ => (1 : ℂ))
  rw [l1_exp, mul_one, Fin.sum_univ_one, mul_one] at h
  have hcc : ‖cc f r (k : ℤ)‖ = term f r k := by
    simp [cc, term, norm_mul, norm_pow, Complex.norm_real, abs_of_pos hr]
  rw [← hcc]
  exact h

theorem bddAbove_term (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r) :
    BddAbove (Set.range (fun k => ‖coeff f k‖ * r ^ k)) :=
  ⟨maxModulus f r, by rintro _ ⟨k, rfl⟩; exact term_le_maxModulus hf hr k⟩

/-- `μ(r) ≤ M(r)`. -/
theorem maxTerm_le_maxModulus (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r) :
    maxTerm f r ≤ maxModulus f r :=
  ciSup_le (fun k => term_le_maxModulus hf hr k)

theorem maxTerm_nonneg (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r) : 0 ≤ maxTerm f r :=
  le_trans (term_nonneg (f := f) r hr.le 0) (le_ciSup (bddAbove_term hf hr) 0)

theorem maxModulus_pos (hf : IsTranscendentalEntire f) {r : ℝ} (hr : 0 < r) : 0 < maxModulus f r := by
  obtain ⟨k, -, hk⟩ := exists_coeff_ne_zero_ge hf 0
  exact lt_of_lt_of_le (term_pos hr hk) (term_le_maxModulus hf.1 hr k)

/-- Theorem 1.1 of the paper from its strong form. -/
theorem liminfClaim_of_frequently (h : FrequentlyClaim) : LiminfClaim := by
  intro f hf
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < r := eventually_gt_atTop 0
  apply liminf_le_of_frequently_le
  · refine ((h f hf).and_eventually hpos).mono ?_
    rintro r ⟨hle, hr⟩
    rw [div_le_iff₀ (maxModulus_pos hf hr)]
    exact hle
  · refine ⟨0, ?_⟩
    simp only [eventually_map]
    filter_upwards [hpos] with r hr
    exact div_nonneg (maxTerm_nonneg hf.1 hr) (maxModulus_pos hf hr).le

/-- `B ≤ 0.63005` from Theorem 1.1. -/
theorem bClaim_of_liminf (h : LiminfClaim) : BClaim := by
  unfold BClaim B
  rcases isEmpty_or_nonempty {f : ℂ → ℂ // IsTranscendentalEntire f} with hE | hN
  · rw [Real.iSup_of_isEmpty]
    norm_num
  · exact ciSup_le (fun f => h f.1 f.2)

end Mt51a
