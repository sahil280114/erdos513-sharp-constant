/-
Two-character cyclic moments and the Section 8 extra-loss comparison in
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.CyclicLoss
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.OrderOfElement

namespace Erdos513.CyclicMoments

open Complex

theorem realPart_moment_two (b : ℂ) :
    (2 * b.re) ^ 2 = 2 * (b ^ 2).re + 2 * normSq b := by
  simp only [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.normSq_apply]
  ring

theorem realPart_moment_three (b : ℂ) :
    (2 * b.re) ^ 3 = 2 * (b ^ 3).re + 6 * normSq b * b.re := by
  simp only [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.normSq_apply]
  ring

theorem realPart_moment_four (b : ℂ) :
    (2 * b.re) ^ 4 =
      2 * (b ^ 4).re + 8 * normSq b * (b ^ 2).re + 6 * (normSq b) ^ 2 := by
  simp only [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.normSq_apply]
  ring

theorem realPart_moment_five (b : ℂ) :
    (2 * b.re) ^ 5 = 2 * (b ^ 5).re + 10 * normSq b * (b ^ 3).re +
      20 * (normSq b) ^ 2 * b.re := by
  simp only [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.normSq_apply]
  ring

section Weighted

variable {ι : Type*} [Fintype ι]

/-- Vanishing a complex phase moment also annihilates its amplitude-scaled
real part. -/
theorem weighted_re_power_eq_zero (w : ι → ℝ) (φ : ι → ℂ) (a : ℂ) (k : ℕ)
    (hk : ∑ i, (w i : ℂ) * (φ i) ^ k = 0) :
    ∑ i, w i * ((a * φ i) ^ k).re = 0 := by
  have he : ∑ i, (w i : ℂ) * (a * φ i) ^ k = 0 := by
    calc
      _ = a ^ k * ∑ i, (w i : ℂ) * (φ i) ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_pow]
        ring
      _ = 0 := by rw [hk, mul_zero]
  have h := congrArg Complex.re he
  simpa using h

/-- All fluctuation moments through degree five, derived from unit phases and
their first five vanishing complex moments. -/
theorem weighted_fluctuation_moments (w : ι → ℝ) (φ : ι → ℂ) (a : ℂ)
    (hw1 : ∑ i, w i = 1) (hunit : ∀ i, normSq (φ i) = 1)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → ∑ i, (w i : ℂ) * (φ i) ^ k = 0) :
    (∑ i, w i * (2 * (a * φ i).re)) = 0 ∧
    (∑ i, w i * (2 * (a * φ i).re) ^ 2) = 2 * normSq a ∧
    (∑ i, w i * (2 * (a * φ i).re) ^ 3) = 0 ∧
    (∑ i, w i * (2 * (a * φ i).re) ^ 4) = 6 * (normSq a) ^ 2 ∧
    (∑ i, w i * (2 * (a * φ i).re) ^ 5) = 0 := by
  have hpow (k : ℕ) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
      ∑ i, w i * ((a * φ i) ^ k).re = 0 :=
    weighted_re_power_eq_zero w φ a k (hmom k hk1 hk5)
  have h1 : ∑ i, w i * (a * φ i).re = 0 := by simpa using hpow 1 (by omega) (by omega)
  have h2 := hpow 2 (by omega) (by omega)
  have h3 := hpow 3 (by omega) (by omega)
  have h4 := hpow 4 (by omega) (by omega)
  have h5 := hpow 5 (by omega) (by omega)
  have hnorm (i : ι) : normSq (a * φ i) = normSq a := by simp [map_mul, hunit i]
  have hlinear (c : ℝ) (g : ι → ℝ) :
      (∑ i, w i * (c * g i)) = c * ∑ i, w i * g i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hlinear, h1, mul_zero]
  · simp only [realPart_moment_two, hnorm, mul_add, Finset.sum_add_distrib]
    rw [hlinear, h2, ← Finset.sum_mul, hw1]
    ring
  · simp only [realPart_moment_three, hnorm, mul_add, Finset.sum_add_distrib]
    rw [hlinear, h3, hlinear, h1]
    ring
  · simp only [realPart_moment_four, hnorm, mul_add, Finset.sum_add_distrib]
    rw [hlinear, h4, hlinear, h2, ← Finset.sum_mul, hw1]
    ring
  · simp only [realPart_moment_five, hnorm, mul_add, Finset.sum_add_distrib]
    rw [hlinear, h5, hlinear, h3, hlinear, h1]
    ring

/-- The squared norm of a two-character scalar test exposes its real-part fluctuation. -/
theorem normSq_two_term (p q φ : ℂ) (hunit : normSq φ = 1) :
    normSq (p + q * φ) = normSq p + normSq q + 2 * ((starRingEnd ℂ) p * q * φ).re := by
  rw [normSq_add, normSq_mul, hunit, mul_one]
  congr 2
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The actual normalized scalar comparison from unit phases whose first five
complex moments vanish; all real fluctuation moments are derived above. -/
theorem weighted_two_character_extra_loss (w : ι → ℝ) (φ : ι → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hunit : ∀ i, normSq (φ i) = 1)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → ∑ i, (w i : ℂ) * (φ i) ^ k = 0)
    (p q : ℂ) (hpq : normSq p + normSq q = 1) :
    normSq p * normSq q / 4 + 15 * (normSq p * normSq q) ^ 2 / 64 ≤
      1 - ∑ i, w i * ‖p + q * φ i‖ := by
  let a := (starRingEnd ℂ) p * q
  let z : ι → ℝ := fun i => 2 * (a * φ i).re
  have hzsq (i : ι) : 1 + z i = normSq (p + q * φ i) := by
    rw [normSq_two_term p q (φ i) (hunit i), hpq]
  have hz : ∀ i, -1 ≤ z i := by
    intro i
    have h := normSq_nonneg (p + q * φ i)
    rw [← hzsq] at h
    linarith
  have hsqrt (i : ι) : Real.sqrt (1 + z i) = ‖p + q * φ i‖ := by
    rw [hzsq]
    exact (Complex.norm_def _).symm
  obtain ⟨h1, h2, h3, h4, h5⟩ := weighted_fluctuation_moments w φ a hw1 hunit hmom
  have ha : normSq a = normSq p * normSq q := by simp [a, normSq_mul, normSq_conj]
  have h := CyclicLoss.two_component_moment_loss w z hw hw1 hz h1 h3 h5 (normSq p) (normSq q)
    (by simpa only [ha, mul_assoc] using h2) (by simpa only [ha] using h4)
  simpa only [hsqrt] using h

end Weighted

section Cyclic

variable {N : ℕ} [NeZero N]

/-- Orthogonality for any positive power below the relative character order. -/
theorem sum_stdAddChar_pow_eq_zero (r : ZMod N) {k : ℕ}
    (hk0 : k ≠ 0) (hk : k < addOrderOf r) :
    ∑ j : ZMod N, (ZMod.stdAddChar (r * j)) ^ k = 0 := by
  have hkr : k • r ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hk0 hk
  have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hkr)
  have he (j : ZMod N) : (ZMod.stdAddChar (r * j)) ^ k =
      ZMod.stdAddChar ((k • r) * j) := by
    rw [← AddChar.map_nsmul_eq_pow]
    congr 1
    simp [nsmul_eq_mul, mul_assoc]
  simpa only [he, AddChar.mulShift_apply] using h

/-- The standard character is unit-valued. -/
theorem normSq_stdAddChar (j : ZMod N) : normSq (ZMod.stdAddChar j) = 1 := by
  rw [Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply, Circle.norm_coe, one_pow]

/-- The uniform weights on `ZMod N` form a probability law. -/
theorem uniform_weight_sum : ∑ _j : ZMod N, (N : ℝ)⁻¹ = 1 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp [ZMod.card, nsmul_eq_mul, hN]

/-- First five moments vanish under the actual relative-order-at-least-six
hypothesis; no cyclic moment identity is assumed here. -/
theorem uniform_stdAddChar_moments (r : ZMod N) (hr : 6 ≤ addOrderOf r) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 5 →
      ∑ j : ZMod N, (((N : ℝ)⁻¹ : ℝ) : ℂ) * (ZMod.stdAddChar (r * j)) ^ k = 0 := by
  intro k hk1 hk5
  rw [← Finset.mul_sum, sum_stdAddChar_pow_eq_zero r (by omega) (by omega), mul_zero]

/-- The actual cyclic real fluctuation moments, as a reusable endpoint. -/
theorem cyclic_fluctuation_moments (r : ZMod N) (hr : 6 ≤ addOrderOf r) (a : ℂ) :
    (∑ j : ZMod N, (N : ℝ)⁻¹ * (2 * (a * ZMod.stdAddChar (r * j)).re)) = 0 ∧
    (∑ j : ZMod N, (N : ℝ)⁻¹ * (2 * (a * ZMod.stdAddChar (r * j)).re) ^ 2) = 2 * normSq a ∧
    (∑ j : ZMod N, (N : ℝ)⁻¹ * (2 * (a * ZMod.stdAddChar (r * j)).re) ^ 3) = 0 ∧
    (∑ j : ZMod N, (N : ℝ)⁻¹ * (2 * (a * ZMod.stdAddChar (r * j)).re) ^ 4) =
      6 * (normSq a) ^ 2 ∧
    (∑ j : ZMod N, (N : ℝ)⁻¹ * (2 * (a * ZMod.stdAddChar (r * j)).re) ^ 5) = 0 :=
  weighted_fluctuation_moments (fun _ : ZMod N => (N : ℝ)⁻¹)
    (fun j => ZMod.stdAddChar (r * j)) a uniform_weight_sum
    (fun j => normSq_stdAddChar (r * j)) (uniform_stdAddChar_moments r hr)

/-- The complete normalized two-character extra-loss bound at relative order
at least six, with orthogonality and all fluctuation moments discharged. -/
theorem cyclic_two_character_extra_bound (r : ZMod N) (hr : 6 ≤ addOrderOf r)
    (p q : ℂ) (hpq : normSq p + normSq q = 1) :
    (∑ j : ZMod N, (N : ℝ)⁻¹ * ‖p + q * ZMod.stdAddChar (r * j)‖) ≤
      1 - normSq p * normSq q / 4 - 15 * (normSq p * normSq q) ^ 2 / 64 := by
  have h := weighted_two_character_extra_loss (fun _ : ZMod N => (N : ℝ)⁻¹)
    (fun j => ZMod.stdAddChar (r * j)) (by intro j; positivity) uniform_weight_sum
    (fun j => normSq_stdAddChar (r * j)) (uniform_stdAddChar_moments r hr) p q hpq
  linarith

/-- Full homogeneous two-character bound, including the zero-amplitude case.
The powers of `sqrt S` are precisely `S^(3/2)` and `S^(7/2)`. -/
theorem cyclic_two_character_extra_bound_homogeneous (r : ZMod N) (hr : 6 ≤ addOrderOf r)
    (p q : ℂ) :
    let A := Real.sqrt (normSq p + normSq q)
    (∑ j : ZMod N, (N : ℝ)⁻¹ * ‖p + q * ZMod.stdAddChar (r * j)‖) ≤
      A - normSq p * normSq q / (4 * A ^ 3) -
        15 * (normSq p * normSq q) ^ 2 / (64 * A ^ 7) := by
  let A := Real.sqrt (normSq p + normSq q)
  change (∑ j : ZMod N, (N : ℝ)⁻¹ * ‖p + q * ZMod.stdAddChar (r * j)‖) ≤
    A - normSq p * normSq q / (4 * A ^ 3) - 15 * (normSq p * normSq q) ^ 2 / (64 * A ^ 7)
  have hAnonneg : 0 ≤ A := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = normSq p + normSq q :=
    Real.sq_sqrt (add_nonneg (normSq_nonneg p) (normSq_nonneg q))
  by_cases hA0 : A = 0
  · have hp : normSq p = 0 := by nlinarith [normSq_nonneg p, normSq_nonneg q]
    have hq : normSq q = 0 := by nlinarith [normSq_nonneg p, normSq_nonneg q]
    have hp0 := normSq_eq_zero.mp hp
    have hq0 := normSq_eq_zero.mp hq
    simp [hp0, hq0, hA0]
  · have hApos : 0 < A := lt_of_le_of_ne hAnonneg (Ne.symm hA0)
    have hAC : (A : ℂ) ≠ 0 := by exact_mod_cast hA0
    let p' := p / (A : ℂ)
    let q' := q / (A : ℂ)
    have hnormA : normSq (A : ℂ) = A ^ 2 := by rw [normSq_ofReal]; ring
    have hp' : normSq p' = normSq p / A ^ 2 := by simp only [p', normSq_div, hnormA]
    have hq' : normSq q' = normSq q / A ^ 2 := by simp only [q', normSq_div, hnormA]
    have hpq : normSq p' + normSq q' = 1 := by
      rw [hp', hq', ← add_div, ← hA2]
      exact div_self (pow_ne_zero _ hA0)
    have h := cyclic_two_character_extra_bound r hr p' q' hpq
    have hpoint (j : ZMod N) : ‖p' + q' * ZMod.stdAddChar (r * j)‖ =
        ‖p + q * ZMod.stdAddChar (r * j)‖ / A := by
      have he : p' + q' * ZMod.stdAddChar (r * j) =
          (p + q * ZMod.stdAddChar (r * j)) / (A : ℂ) := by
        dsimp [p', q']
        field_simp
      rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hApos]
    have hs : (∑ j : ZMod N, (N : ℝ)⁻¹ * ‖p + q * ZMod.stdAddChar (r * j)‖) / A ≤
        1 - (normSq p / A ^ 2) * (normSq q / A ^ 2) / 4 -
          15 * ((normSq p / A ^ 2) * (normSq q / A ^ 2)) ^ 2 / 64 := by
      simpa only [hpoint, ← mul_div_assoc, ← Finset.sum_div, hp', hq'] using h
    calc
      _ ≤ (1 - (normSq p / A ^ 2) * (normSq q / A ^ 2) / 4 -
          15 * ((normSq p / A ^ 2) * (normSq q / A ^ 2)) ^ 2 / 64) * A :=
        (div_le_iff₀ hApos).1 hs
      _ = _ := by
        field_simp

/-- Removing a common character changes no sample norm. -/
theorem norm_two_characters (p q : ℂ) (r₀ r₁ j : ZMod N) :
    ‖p * ZMod.stdAddChar (r₀ * j) + q * ZMod.stdAddChar (r₁ * j)‖ =
      ‖p + q * ZMod.stdAddChar ((r₁ - r₀) * j)‖ := by
  have hprod : ZMod.stdAddChar (r₀ * j) * ZMod.stdAddChar ((r₁ - r₀) * j) =
      ZMod.stdAddChar (r₁ * j) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hfactor : p * ZMod.stdAddChar (r₀ * j) + q * ZMod.stdAddChar (r₁ * j) =
      ZMod.stdAddChar (r₀ * j) * (p + q * ZMod.stdAddChar ((r₁ - r₀) * j)) := by
    calc
      _ = ZMod.stdAddChar (r₀ * j) * p +
          q * (ZMod.stdAddChar (r₀ * j) * ZMod.stdAddChar ((r₁ - r₀) * j)) := by
        rw [hprod]
        ring
      _ = _ := by ring
  rw [hfactor, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]

/-- The manuscript's full extra two-residue comparison, with the actual
relative-order hypothesis and unrestricted complex amplitudes. -/
theorem cyclic_two_residue_extra_bound (r₀ r₁ : ZMod N)
    (hr : 6 ≤ addOrderOf (r₁ - r₀)) (p q : ℂ) :
    let A := Real.sqrt (normSq p + normSq q)
    (∑ j : ZMod N, (N : ℝ)⁻¹ *
        ‖p * ZMod.stdAddChar (r₀ * j) + q * ZMod.stdAddChar (r₁ * j)‖) ≤
      A - normSq p * normSq q / (4 * A ^ 3) -
        15 * (normSq p * normSq q) ^ 2 / (64 * A ^ 7) := by
  simpa only [norm_two_characters] using
    cyclic_two_character_extra_bound_homogeneous (r₁ - r₀) hr p q

end Cyclic

end Erdos513.CyclicMoments
