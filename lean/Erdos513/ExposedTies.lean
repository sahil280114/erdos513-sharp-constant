/-
Bessel bounds and exclusion of triple maximum-term ties for actual entire functions.
This formalizes an input to Section 5 of Howe--Huffman--Kohlmeyer--Kruer,
Hexagon 2611.00583v1, using Tejasvi Singh Tomar's Cauchy coefficient formula
and Mathlib's interval Parseval identity. The imported Tomar source retains its
Apache-2.0 notices. New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.AnalyticBasic
import Mathlib.Analysis.Fourier.AddCircle

namespace Erdos513.Analytic

open Complex MeasureTheory Metric intervalIntegral
open scoped Real

/-- Tomar's scaled Taylor coefficients are exactly the normalized Fourier
coefficients of the circle restriction. Negative coefficients are included. -/
theorem cc_eq_fourierCoeffOn {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) (k : ℤ) :
    Mt51a.cc f r k = fourierCoeffOn (by positivity : (0 : ℝ) < 2 * π)
      (fun θ => f (circleMap 0 r θ)) k := by
  rw [Mt51a.cc_eq_integral hf hr, fourierCoeffOn_eq_integral]
  simp only [sub_zero, one_div, Complex.real_smul]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [fourier_coe_apply, smul_eq_mul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : 2 * (π : ℂ) * I * (-k : ℤ) * θ / (2 * (π : ℂ)) =
      -(k : ℂ) * θ * I := by
    push_cast
    field_simp
  simp only [sub_zero, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [he, mul_comm]

/-- The circle restriction is square integrable, with its bound supplied by
the actual maximum modulus. -/
theorem circle_memLp_two {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) :
    MemLp (fun θ => f (circleMap 0 r θ)) 2
      (volume.restrict (Set.Ioc (0 : ℝ) (2 * π))) := by
  have hc : Continuous (fun θ => f (circleMap 0 r θ)) :=
    hf.continuous.comp (continuous_circleMap 0 r)
  exact MemLp.of_bound hc.aestronglyMeasurable (Mt51a.maxModulus f r)
    (Filter.Eventually.of_forall (Mt51a.norm_le_maxModulus hf.continuous hr.le))

/-- Parseval for the scaled Taylor coefficients, extended by zero to negative indices. -/
theorem hasSum_sq_cc {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) :
    HasSum (fun k : ℤ => ‖Mt51a.cc f r k‖ ^ 2)
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 r θ)‖ ^ 2) := by
  have hp := hasSum_sq_fourierCoeffOn (by positivity : (0 : ℝ) < 2 * π)
    (circle_memLp_two hf hr)
  simpa only [← cc_eq_fourierCoeffOn hf hr, sub_zero, smul_eq_mul] using hp

/-- Every finite sum of squared scaled coefficients is bounded by the square
of the maximum modulus. This is an unconditional Bessel estimate for an entire function. -/
theorem sum_sq_cc_le_maxModulus_sq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) (s : Finset ℤ) :
    ∑ k ∈ s, ‖Mt51a.cc f r k‖ ^ 2 ≤ (Mt51a.maxModulus f r) ^ 2 := by
  have hB := sum_le_hasSum s (fun k _ => sq_nonneg ‖Mt51a.cc f r k‖)
    (hasSum_sq_cc hf hr)
  have hc : Continuous (fun θ => f (circleMap 0 r θ)) :=
    hf.continuous.comp (continuous_circleMap 0 r)
  have hI : (∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 r θ)‖ ^ 2) ≤
      (2 * π) * (Mt51a.maxModulus f r) ^ 2 := by
    calc
      _ ≤ ∫ _θ in (0 : ℝ)..2 * π, (Mt51a.maxModulus f r) ^ 2 := by
        apply intervalIntegral.integral_mono_on (by positivity)
          ((hc.norm.pow 2).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        intro θ _
        exact pow_le_pow_left₀ (norm_nonneg _) (Mt51a.norm_le_maxModulus hf.continuous hr.le θ) 2
      _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul]
  apply hB.trans
  have h := mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ (2 * π)⁻¹)
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  simpa only [← mul_assoc, inv_mul_cancel₀ hπ, one_mul] using h

/-- At a nonnegative frequency, the norm of the complex scaled coefficient is
the maximum-term development's real nonnegative term. -/
theorem norm_cc_nat {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ‖Mt51a.cc f r (k : ℤ)‖ = Mt51a.term f r k := by
  simp [Mt51a.cc, Mt51a.term, norm_pow, Complex.norm_real, abs_of_pos hr]

/-- Natural-indexed form of Bessel's bound, directly in terms of Taylor terms. -/
theorem sum_sq_term_le_maxModulus_sq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) (s : Finset ℕ) :
    ∑ k ∈ s, (Mt51a.term f r k) ^ 2 ≤ (Mt51a.maxModulus f r) ^ 2 := by
  have h := sum_sq_cc_le_maxModulus_sq hf hr (s.image (fun k : ℕ => (k : ℤ)))
  rw [Finset.sum_image] at h
  · simpa only [norm_cc_nat hr] using h
  · intro a _ b _ hab
    exact Int.ofNat_injective hab

/-- Any finite collection of simultaneously maximal terms pays its full
cardinality in the squared-modulus bound. -/
theorem card_mul_maxTerm_sq_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) (s : Finset ℕ)
    (hs : ∀ k ∈ s, Mt51a.term f r k = Mt51a.maxTerm f r) :
    (s.card : ℝ) * (Mt51a.maxTerm f r) ^ 2 ≤ (Mt51a.maxModulus f r) ^ 2 := by
  have h := sum_sq_term_le_maxModulus_sq hf hr s
  have he : (∑ k ∈ s, (Mt51a.term f r k) ^ 2) =
      (s.card : ℝ) * (Mt51a.maxTerm f r) ^ 2 := by
    calc
      _ = ∑ _k ∈ s, (Mt51a.maxTerm f r) ^ 2 := by
        exact Finset.sum_congr rfl (fun k hk => congrArg (fun x : ℝ => x ^ 2) (hs k hk))
      _ = _ := by simp
  rwa [he] at h

/-- Under a strict `M/μ < √3` cap, at most two distinct Taylor terms can attain
the maximum. This theorem concerns the actual entire function, with no Bessel hypothesis. -/
theorem card_maximal_terms_le_two_of_pos {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) (hμ : 0 < Mt51a.maxTerm f r)
    (hcap : Mt51a.maxModulus f r / Mt51a.maxTerm f r < Real.sqrt 3)
    (s : Finset ℕ) (hs : ∀ k ∈ s, Mt51a.term f r k = Mt51a.maxTerm f r) :
    s.card ≤ 2 := by
  have hM : 0 < Mt51a.maxModulus f r :=
    hμ.trans_le (Mt51a.maxTerm_le_maxModulus hf hr)
  have hcap' := (div_lt_iff₀ hμ).1 hcap
  have hsq : (Mt51a.maxModulus f r) ^ 2 <
      (Real.sqrt 3 * Mt51a.maxTerm f r) ^ 2 :=
    (sq_lt_sq₀ hM.le (mul_nonneg (Real.sqrt_nonneg 3) hμ.le)).2 hcap'
  rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)] at hsq
  have hB := card_mul_maxTerm_sq_le hf hr s hs
  by_contra h
  have hc : (3 : ℝ) ≤ s.card := by exact_mod_cast (show 3 ≤ s.card by omega)
  have ht := mul_le_mul_of_nonneg_right hc (sq_nonneg (Mt51a.maxTerm f r))
  linarith

/-- For transcendental entire functions, positivity of the maximum term is automatic. -/
theorem card_maximal_terms_le_two {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f)
    {r : ℝ} (hr : 0 < r) (hcap : Mt51a.maxModulus f r / Mt51a.maxTerm f r < Real.sqrt 3)
    (s : Finset ℕ) (hs : ∀ k ∈ s, Mt51a.term f r k = Mt51a.maxTerm f r) :
    s.card ≤ 2 :=
  card_maximal_terms_le_two_of_pos hf.1 hr (maxTerm_pos hf hr) hcap s hs

/-- The cardinal bound in the existing `Mt51a.IsMax` interface. -/
theorem card_isMax_le_two {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f)
    {r : ℝ} (hr : 0 < r) (hcap : Mt51a.maxModulus f r / Mt51a.maxTerm f r < Real.sqrt 3)
    (s : Finset ℕ) (hs : ∀ k ∈ s, Mt51a.IsMax f r k) : s.card ≤ 2 := by
  apply card_maximal_terms_le_two hf hr hcap s
  intro k hk
  exact (Mt51a.maxTerm_eq_of_isMax (hs k hk)).symm

/-- Convenient normalized-cap form used in the universal reduction. -/
theorem card_isMax_le_two_of_cap {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f)
    {r C : ℝ} (hr : 0 < r) (hC : C < Real.sqrt 3)
    (hcap : Mt51a.maxModulus f r ≤ C * Mt51a.maxTerm f r)
    (s : Finset ℕ) (hs : ∀ k ∈ s, Mt51a.IsMax f r k) : s.card ≤ 2 := by
  apply card_isMax_le_two hf hr _ s hs
  exact ((div_le_iff₀ (maxTerm_pos hf hr)).2 hcap).trans_lt hC

/-- No three pairwise distinct indices can be simultaneous maximum terms
under a cap strictly below the square root of three. -/
theorem not_three_distinct_isMax {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f)
    {r C : ℝ} (hr : 0 < r) (hC : C < Real.sqrt 3)
    (hcap : Mt51a.maxModulus f r ≤ C * Mt51a.maxTerm f r)
    {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ (Mt51a.IsMax f r a ∧ Mt51a.IsMax f r b ∧ Mt51a.IsMax f r c) := by
  rintro ⟨ha, hb, hc⟩
  have hs : ∀ k ∈ ({a, b, c} : Finset ℕ), Mt51a.IsMax f r k := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hcard := card_isMax_le_two_of_cap hf hr hC hcap {a, b, c} hs
  have hthree : ({a, b, c} : Finset ℕ).card = 3 := by simp [hab, hac, hbc]
  omega

end Erdos513.Analytic
