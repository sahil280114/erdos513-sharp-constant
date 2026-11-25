/-
Actual sparse three-character moments for Section 8 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.CyclicMoments
import Erdos513.CyclicComparisons
import Erdos513.Correction

namespace Erdos513.CyclicSparseMoments

open Complex
local notation "cj" => (starRingEnd ℂ)

noncomputable def squarePositive (a b c x : ℂ) : ℂ :=
  (2 * cj a * b + 2 * cj b * c) * x +
  (2 * cj a * c + a ^ 2) * x ^ 2 + (2 * a * b) * x ^ 3 +
  (2 * a * c + b ^ 2) * x ^ 4 + (2 * b * c) * x ^ 5 + c ^ 2 * x ^ 6

noncomputable def cubePositive (a b c x : ℂ) : ℂ :=
  (3 * (cj a) ^ 2 * c + 3 * cj a * a ^ 2 + 6 * cj b * a * b +
    6 * cj c * a * c + 3 * cj c * b ^ 2) * x +
  (6 * cj a * a * b + 6 * cj b * a * c + 3 * cj b * b ^ 2 +
    6 * cj c * b * c) * x ^ 2 +
  (6 * cj a * a * c + 3 * cj a * b ^ 2 + 6 * cj b * b * c +
    3 * cj c * c ^ 2 + a ^ 3) * x ^ 3 +
  (6 * cj a * b * c + 3 * cj b * c ^ 2 + 3 * a ^ 2 * b) * x ^ 4 +
  (3 * cj a * c ^ 2 + 3 * a ^ 2 * c + 3 * a * b ^ 2) * x ^ 5 +
  (6 * a * b * c + b ^ 3) * x ^ 6 +
  (3 * a * c ^ 2 + 3 * b ^ 2 * c) * x ^ 7 +
  (3 * b * c ^ 2) * x ^ 8 + c ^ 3 * x ^ 9

theorem conj_eq_inv_of_normSq_eq_one {x : ℂ} (hx : normSq x = 1) :
    cj x = x⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← normSq_eq_conj_mul_self, hx, ofReal_one]

/-- Exact positive-harmonic decomposition of the squared real fluctuation. -/
theorem three_harmonic_square (a b c x : ℂ) (hx : normSq x = 1) :
    (2 * (a * x + b * x ^ 2 + c * x ^ 3).re) ^ 2 =
      2 * (normSq a + normSq b + normSq c) + 2 * (squarePositive a b c x).re := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hcj := conj_eq_inv_of_normSq_eq_one hx
  have he : ((a * x + b * x ^ 2 + c * x ^ 3) +
      cj (a * x + b * x ^ 2 + c * x ^ 3)) ^ 2 =
      (2 * (normSq a + normSq b + normSq c) : ℝ) +
        (squarePositive a b c x + cj (squarePositive a b c x)) := by
    simp only [squarePositive, ofReal_mul, ofReal_add, ofReal_ofNat,
      normSq_eq_conj_mul_self, map_add, map_mul, map_pow, map_ofNat,
      starRingEnd_apply, star_star] at *
    rw [hcj]
    field_simp
    ring
  rw [Complex.add_conj, Complex.add_conj] at he
  exact_mod_cast he

/-- Exact positive-harmonic decomposition of the cubed real fluctuation. -/
theorem three_harmonic_cube (a b c x : ℂ) (hx : normSq x = 1) :
    (2 * (a * x + b * x ^ 2 + c * x ^ 3).re) ^ 3 =
      6 * (a ^ 2 * cj b + 2 * a * b * cj c).re + 2 * (cubePositive a b c x).re := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hcj := conj_eq_inv_of_normSq_eq_one hx
  have he : ((a * x + b * x ^ 2 + c * x ^ 3) +
      cj (a * x + b * x ^ 2 + c * x ^ 3)) ^ 3 =
      3 * ((a ^ 2 * cj b + 2 * a * b * cj c) +
        cj (a ^ 2 * cj b + 2 * a * b * cj c)) +
      (cubePositive a b c x + cj (cubePositive a b c x)) := by
    simp only [cubePositive, map_add, map_mul, map_pow, map_ofNat,
      starRingEnd_apply, star_star] at *
    rw [hcj]
    field_simp
    ring
  rw [Complex.add_conj, Complex.add_conj, Complex.add_conj] at he
  norm_cast at he
  linarith

section Weighted

variable {ι : Type*} [Fintype ι]

theorem weighted_harmonic_eq_zero (w : ι → ℝ) (φ : ι → ℂ) (d : ℂ) (k : ℕ)
    (hk : ∑ i, (w i : ℂ) * (φ i) ^ k = 0) :
    ∑ i, w i * (d * (φ i) ^ k).re = 0 := by
  simpa using CyclicMoments.weighted_re_power_eq_zero w (fun i => (φ i) ^ k) d 1
    (by simpa using hk)

/-- The first three real moments are derived from unit phases and vanishing
positive moments through degree nine. -/
theorem weighted_three_harmonic_moments (w : ι → ℝ) (φ : ι → ℂ) (a b c : ℂ)
    (hw1 : ∑ i, w i = 1) (hunit : ∀ i, normSq (φ i) = 1)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ 9 → ∑ i, (w i : ℂ) * (φ i) ^ k = 0) :
    (∑ i, w i * (2 * (a * φ i + b * (φ i) ^ 2 + c * (φ i) ^ 3).re)) = 0 ∧
    (∑ i, w i * (2 * (a * φ i + b * (φ i) ^ 2 + c * (φ i) ^ 3).re) ^ 2) =
      2 * (normSq a + normSq b + normSq c) ∧
    (∑ i, w i * (2 * (a * φ i + b * (φ i) ^ 2 + c * (φ i) ^ 3).re) ^ 3) =
      6 * (a ^ 2 * cj b + 2 * a * b * cj c).re := by
  have h (d : ℂ) (k : ℕ) (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
      ∑ i, w i * (d * (φ i) ^ k).re = 0 :=
    weighted_harmonic_eq_zero w φ d k (hmom k hk1 hk9)
  have h1 (d : ℂ) : ∑ i, w i * (d * φ i).re = 0 := by
    simpa using h d 1 (by omega) (by omega)
  have h2 (d : ℂ) := h d 2 (by omega) (by omega)
  have h3 (d : ℂ) := h d 3 (by omega) (by omega)
  have h4 (d : ℂ) := h d 4 (by omega) (by omega)
  have h5 (d : ℂ) := h d 5 (by omega) (by omega)
  have h6 (d : ℂ) := h d 6 (by omega) (by omega)
  have h7 (d : ℂ) := h d 7 (by omega) (by omega)
  have h8 (d : ℂ) := h d 8 (by omega) (by omega)
  have h9 (d : ℂ) := h d 9 (by omega) (by omega)
  have hlinear (d : ℝ) (g : ι → ℝ) :
      (∑ i, w i * (d * g i)) = d * ∑ i, w i * g i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsq : ∑ i, w i * (squarePositive a b c (φ i)).re = 0 := by
    simp only [squarePositive, add_re, mul_add, Finset.sum_add_distrib,
      h1, h2, h3, h4, h5, h6, add_zero]
  have hcu : ∑ i, w i * (cubePositive a b c (φ i)).re = 0 := by
    simp only [cubePositive, add_re, mul_add, Finset.sum_add_distrib,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlinear]
    simp only [add_re, mul_add, Finset.sum_add_distrib, h1, h2, h3, add_zero, mul_zero]
  · simp only [three_harmonic_square _ _ _ _ (hunit _), mul_add, Finset.sum_add_distrib]
    simp only [hlinear, ← Finset.sum_mul, hw1, one_mul, hsq, mul_zero, add_zero]
  · simp only [three_harmonic_cube _ _ _ _ (hunit _), mul_add, Finset.sum_add_distrib]
    simp only [hlinear, ← Finset.sum_mul, hw1, one_mul, hcu, mul_zero, add_zero]

end Weighted

/-- The actual squared sparse scalar test exposes precisely three harmonics. -/
theorem normSq_sparse_test (p q t x : ℂ) (hx : normSq x = 1) :
    normSq (p + q * x + t * x ^ 3) = normSq p + normSq q + normSq t +
      2 * (cj p * q * x + cj q * t * x ^ 2 + cj p * t * x ^ 3).re := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hcj := conj_eq_inv_of_normSq_eq_one hx
  have he : (normSq (p + q * x + t * x ^ 3) : ℂ) =
      (normSq p + normSq q + normSq t : ℝ) +
      ((cj p * q * x + cj q * t * x ^ 2 + cj p * t * x ^ 3) +
        cj (cj p * q * x + cj q * t * x ^ 2 + cj p * t * x ^ 3)) := by
    simp only [ofReal_add, normSq_eq_conj_mul_self, map_add, map_mul, map_pow,
      starRingEnd_apply, star_star] at *
    rw [hcj]
    field_simp
    ring
  rw [Complex.add_conj] at he
  exact_mod_cast he

/-- A homogeneous cubic coefficient bound, valid also when a coefficient
vanishes. This converts the proved sparse ratio into the moment inequality. -/
theorem sparse_cubic_coefficient_bound {A x y : ℝ}
    (hA : 0 ≤ A) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    12 * A * x ^ 2 * y ^ 2 + 6 * A * x ^ 3 * y ≤
      (17 / 8 : ℝ) * (A + x ^ 2 + y ^ 2) * (A * x ^ 2 + A * y ^ 2 + x ^ 2 * y ^ 2) := by
  by_cases hAz : A = 0
  · subst A
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    positivity
  by_cases hyz : y = 0
  · subst y
    simp only [zero_pow (by omega : 2 ≠ 0), mul_zero, add_zero]
    positivity
  have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hyz)
  have hS : 0 < A + x ^ 2 + y ^ 2 := by positivity
  have hE : 0 < A * x ^ 2 + A * y ^ 2 + x ^ 2 * y ^ 2 := by positivity
  have h := CyclicComparisons.sparse_ratio_le_seventeen_sixteenths
    (u := x / y) (v := y ^ 2 / A) (by positivity) (by positivity)
  have he : 3 * (x / y) ^ 2 * (x / y + 2) * (y ^ 2 / A) /
      ((1 + (1 + (x / y) ^ 2) * (y ^ 2 / A)) *
        (1 + (x / y) ^ 2 + (x / y) ^ 2 * (y ^ 2 / A))) =
      (3 * A * x ^ 2 * y * (x + 2 * y)) /
        ((A + x ^ 2 + y ^ 2) * (A * x ^ 2 + A * y ^ 2 + x ^ 2 * y ^ 2)) := by
    field_simp
    ring
  rw [he] at h
  have hc := (div_le_iff₀ (mul_pos hS hE)).mp h
  nlinarith only [hc]

/-- The triangle contribution is real; the only extra sparse cubic term is
bounded by the product of its coefficient magnitudes. -/
theorem sparse_cubic_real_bound (p q t : ℂ) :
    6 * ((cj p * q) ^ 2 * cj (cj q * t) +
        2 * (cj p * q) * (cj q * t) * cj (cj p * t)).re ≤
      12 * normSq p * normSq q * normSq t +
        6 * normSq p * ‖q‖ ^ 3 * ‖t‖ := by
  have hid : (cj p * q) * (cj q * t) * cj (cj p * t) =
      ((normSq p * normSq q * normSq t : ℝ) : ℂ) := by
    simp only [ofReal_mul, normSq_eq_conj_mul_self, map_mul,
      starRingEnd_apply, star_star]
    ring
  have hn := Complex.re_le_norm ((cj p * q) ^ 2 * cj (cj q * t))
  have hnorm : ‖(cj p * q) ^ 2 * cj (cj q * t)‖ =
      normSq p * ‖q‖ ^ 3 * ‖t‖ := by
    simp only [norm_mul, norm_pow, norm_conj, Complex.normSq_eq_norm_sq]
    ring
  rw [hnorm] at hn
  have he : 2 * (cj p * q) * (cj q * t) * cj (cj p * t) =
      2 * (((normSq p * normSq q * normSq t : ℝ) : ℂ)) := by
    rw [← hid]
    ring
  have hr : (2 * (((normSq p * normSq q * normSq t : ℝ) : ℂ))).re =
      2 * (normSq p * normSq q * normSq t) := by norm_num
  rw [he, add_re, hr]
  nlinarith only [hn]

section WeightedSparse

variable {ι : Type*} [Fintype ι]

/-- The complete normalized sparse three-character comparison. The required
real moment inequality is derived from the actual scalar test. -/
theorem weighted_sparse_mean_bound (w : ι → ℝ) (φ : ι → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hunit : ∀ i, normSq (φ i) = 1)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ 9 → ∑ i, (w i : ℂ) * (φ i) ^ k = 0)
    (p q t : ℂ) (hpqt : normSq p + normSq q + normSq t = 1) :
    (∑ i, w i * ‖p + q * φ i + t * (φ i) ^ 3‖) ≤
      1 - (21 / 125 : ℝ) *
        (normSq p * normSq q + normSq p * normSq t + normSq q * normSq t) := by
  let a := cj p * q
  let b := cj q * t
  let c := cj p * t
  let z : ι → ℝ := fun i => 2 * (a * φ i + b * (φ i) ^ 2 + c * (φ i) ^ 3).re
  have hzsq (i : ι) : 1 + z i = normSq (p + q * φ i + t * (φ i) ^ 3) := by
    rw [normSq_sparse_test p q t (φ i) (hunit i), hpqt]
  have hz : ∀ i, -1 ≤ z i := by
    intro i
    have h := normSq_nonneg (p + q * φ i + t * (φ i) ^ 3)
    rw [← hzsq] at h
    linarith
  have hsqrt (i : ι) : Real.sqrt (1 + z i) = ‖p + q * φ i + t * (φ i) ^ 3‖ := by
    rw [hzsq]
    exact (Complex.norm_def _).symm
  obtain ⟨h1,h2,h3⟩ := weighted_three_harmonic_moments w φ a b c hw1 hunit hmom
  have hE : normSq a + normSq b + normSq c =
      normSq p * normSq q + normSq p * normSq t + normSq q * normSq t := by
    simp only [a,b,c,normSq_mul,normSq_conj]
    ring
  have hc := sparse_cubic_coefficient_bound (A := normSq p) (x := ‖q‖) (y := ‖t‖)
    (normSq_nonneg _) (norm_nonneg _) (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq q, ← Complex.normSq_eq_norm_sq t, hpqt] at hc
  have hm : (∑ i, w i * (z i) ^ 3) ≤ (17 / 16 : ℝ) * (∑ i, w i * (z i) ^ 2) := by
    change (∑ i, w i * (2 * (a * φ i + b * (φ i) ^ 2 + c * (φ i) ^ 3).re) ^ 3) ≤ _
    rw [h3]
    change _ ≤ (17 / 16 : ℝ) * (∑ i, w i * (2 * (a * φ i + b * (φ i) ^ 2 + c * (φ i) ^ 3).re) ^ 2)
    rw [h2, hE]
    have hb := sparse_cubic_real_bound p q t
    change 6 * ((cj p * q) ^ 2 * cj (cj q * t) +
        2 * (cj p * q) * (cj q * t) * cj (cj p * t)).re ≤ _
    nlinarith only [hc, hb]
  have h := CyclicComparisons.weighted_loss_of_sparse_moment_bound w z hw hw1 hz h1 hm
  change (21 / 250 : ℝ) *
      (∑ i, w i * (2 * (a * φ i + b * (φ i) ^ 2 + c * (φ i) ^ 3).re) ^ 2) ≤ _ at h
  rw [h2, hE] at h
  simp only [hsqrt] at h
  linarith

end WeightedSparse

section CyclicSparse

variable {N : ℕ} [NeZero N]

/-- Relative order at least ten discharges all phase moments through degree
nine, including cyclic periods larger than the relative order. -/
theorem uniform_sparse_moments (r : ZMod N) (hr : 10 ≤ addOrderOf r) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 9 →
      ∑ j : ZMod N, (((N : ℝ)⁻¹ : ℝ) : ℂ) * (ZMod.stdAddChar (r * j)) ^ k = 0 := by
  intro k hk1 hk9
  rw [← Finset.mul_sum, CyclicMoments.sum_stdAddChar_pow_eq_zero r (by omega) (by omega), mul_zero]

/-- The manuscript's normalized sparse all-pairs loss for actual cyclic
characters on support `{0,r,3r}`. There are no moment premises. -/
theorem cyclic_sparse_mean_bound (r : ZMod N) (hr : 10 ≤ addOrderOf r)
    (p q t : ℂ) (hpqt : normSq p + normSq q + normSq t = 1) :
    (∑ j : ZMod N, (N : ℝ)⁻¹ *
        ‖p + q * ZMod.stdAddChar (r * j) + t * (ZMod.stdAddChar (r * j)) ^ 3‖) ≤
      1 - (21 / 125 : ℝ) *
        (normSq p * normSq q + normSq p * normSq t + normSq q * normSq t) :=
  weighted_sparse_mean_bound (fun _ : ZMod N => (N : ℝ)⁻¹)
    (fun j => ZMod.stdAddChar (r * j)) (by intro j; positivity)
    CyclicMoments.uniform_weight_sum (fun j => CyclicMoments.normSq_stdAddChar (r*j))
    (uniform_sparse_moments r hr) p q t hpqt

/-- The homogeneous sparse comparison, including all zero-amplitude cases.
The denominator is `S^(3/2)` as the third power of the nonnegative square root. -/
theorem cyclic_sparse_mean_bound_homogeneous (r : ZMod N) (hr : 10 ≤ addOrderOf r)
    (p q t : ℂ) :
    let A := Real.sqrt (normSq p + normSq q + normSq t)
    (∑ j : ZMod N, (N : ℝ)⁻¹ *
        ‖p + q * ZMod.stdAddChar (r * j) + t * (ZMod.stdAddChar (r * j)) ^ 3‖) ≤
      A - (21 / 125 : ℝ) *
        (normSq p * normSq q + normSq p * normSq t + normSq q * normSq t) / A ^ 3 := by
  let A := Real.sqrt (normSq p + normSq q + normSq t)
  change (∑ j : ZMod N, (N : ℝ)⁻¹ *
      ‖p + q * ZMod.stdAddChar (r*j) + t * (ZMod.stdAddChar (r*j))^3‖) ≤
    A - (21/125:ℝ) * (normSq p*normSq q + normSq p*normSq t + normSq q*normSq t)/A^3
  have hA0le : 0 ≤ A := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = normSq p + normSq q + normSq t :=
    Real.sq_sqrt (add_nonneg (add_nonneg (normSq_nonneg p) (normSq_nonneg q)) (normSq_nonneg t))
  by_cases hA0 : A = 0
  · have hp : normSq p = 0 := by nlinarith [normSq_nonneg p,normSq_nonneg q,normSq_nonneg t]
    have hq : normSq q = 0 := by nlinarith [normSq_nonneg p,normSq_nonneg q,normSq_nonneg t]
    have ht : normSq t = 0 := by nlinarith [normSq_nonneg p,normSq_nonneg q,normSq_nonneg t]
    have hp0 := normSq_eq_zero.mp hp
    have hq0 := normSq_eq_zero.mp hq
    have ht0 := normSq_eq_zero.mp ht
    simp [hp0,hq0,ht0,hA0]
  · have hAp : 0 < A := lt_of_le_of_ne hA0le (Ne.symm hA0)
    have hAC : (A:ℂ) ≠ 0 := by exact_mod_cast hA0
    let p' := p / (A:ℂ)
    let q' := q / (A:ℂ)
    let t' := t / (A:ℂ)
    have hnormA : normSq (A:ℂ) = A^2 := by rw [normSq_ofReal]; ring
    have hp' : normSq p' = normSq p / A^2 := by simp only [p',normSq_div,hnormA]
    have hq' : normSq q' = normSq q / A^2 := by simp only [q',normSq_div,hnormA]
    have ht' : normSq t' = normSq t / A^2 := by simp only [t',normSq_div,hnormA]
    have hsum : normSq p' + normSq q' + normSq t' = 1 := by
      rw [hp',hq',ht',← add_div,← add_div,← hA2]
      exact div_self (pow_ne_zero _ hA0)
    have h := cyclic_sparse_mean_bound r hr p' q' t' hsum
    have hpoint (j : ZMod N) :
        ‖p' + q' * ZMod.stdAddChar (r*j) + t' * (ZMod.stdAddChar (r*j))^3‖ =
        ‖p + q * ZMod.stdAddChar (r*j) + t * (ZMod.stdAddChar (r*j))^3‖ / A := by
      have he : p' + q' * ZMod.stdAddChar (r*j) + t' * (ZMod.stdAddChar (r*j))^3 =
          (p + q * ZMod.stdAddChar (r*j) + t * (ZMod.stdAddChar (r*j))^3)/(A:ℂ) := by
        dsimp [p',q',t']
        field_simp
      rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hAp]
    have hs : (∑ j : ZMod N, (N:ℝ)⁻¹ *
        ‖p + q * ZMod.stdAddChar (r*j) + t * (ZMod.stdAddChar (r*j))^3‖)/A ≤
        1 - (21/125:ℝ) * ((normSq p/A^2)*(normSq q/A^2) +
          (normSq p/A^2)*(normSq t/A^2) + (normSq q/A^2)*(normSq t/A^2)) := by
      simpa only [hpoint,← mul_div_assoc,← Finset.sum_div,hp',hq',ht'] using h
    calc
      _ ≤ (1 - (21/125:ℝ) * ((normSq p/A^2)*(normSq q/A^2) +
          (normSq p/A^2)*(normSq t/A^2) + (normSq q/A^2)*(normSq t/A^2))) * A :=
        (div_le_iff₀ hAp).1 hs
      _ = _ := by field_simp

theorem stdAddChar_three (r j : ZMod N) :
    (ZMod.stdAddChar (r*j))^3 = ZMod.stdAddChar ((3 • r)*j) := by
  rw [← AddChar.map_nsmul_eq_pow]
  congr 1
  simp [nsmul_eq_mul,mul_assoc]

/-- The bound written directly with the three residue classes. -/
theorem cyclic_sparse_residue_bound (r : ZMod N) (hr : 10 ≤ addOrderOf r)
    (p q t : ℂ) :
    let A := Real.sqrt (normSq p + normSq q + normSq t)
    (∑ j : ZMod N, (N : ℝ)⁻¹ *
        ‖p + q * ZMod.stdAddChar (r*j) + t * ZMod.stdAddChar ((3 • r)*j)‖) ≤
      A - (21/125:ℝ) *
        (normSq p*normSq q + normSq p*normSq t + normSq q*normSq t)/A^3 := by
  simpa only [stdAddChar_three] using cyclic_sparse_mean_bound_homogeneous r hr p q t

/-- Reflection of a residue triple is implemented by conjugation and a unit
character. Thus it preserves every scalar sample norm, not just set membership. -/
theorem norm_corrected_reflected_test (u v j : ZMod N) (hrel : u + 2 • v = 0)
    (p q t : ℂ) :
    ‖cj t + cj p * ZMod.stdAddChar (v*j) + cj q * ZMod.stdAddChar ((3 • v)*j)‖ =
      ‖p + q * ZMod.stdAddChar (u*j) + t * ZMod.stdAddChar (v*j)‖ := by
  have hprod : ZMod.stdAddChar (v*j) * cj (ZMod.stdAddChar (u*j)) =
      ZMod.stdAddChar ((3 • v)*j) := by
    rw [conj_eq_inv_of_normSq_eq_one (CyclicMoments.normSq_stdAddChar (u*j)),
      ← div_eq_mul_inv,← AddChar.map_sub_eq_div]
    congr 1
    rw [← sub_mul,Erdos513.sameSignRelation_reflect hrel]
  have hone : ZMod.stdAddChar (v*j) * cj (ZMod.stdAddChar (v*j)) = 1 := by
    rw [mul_comm,← normSq_eq_conj_mul_self,CyclicMoments.normSq_stdAddChar (v*j),ofReal_one]
  have hfactor : cj t + cj p * ZMod.stdAddChar (v*j) +
      cj q * ZMod.stdAddChar ((3 • v)*j) =
      ZMod.stdAddChar (v*j) * cj (p + q*ZMod.stdAddChar (u*j) + t*ZMod.stdAddChar (v*j)) := by
    calc
      _ = cj t * (ZMod.stdAddChar (v*j) * cj (ZMod.stdAddChar (v*j))) +
          cj p * ZMod.stdAddChar (v*j) +
          cj q * (ZMod.stdAddChar (v*j) * cj (ZMod.stdAddChar (u*j))) := by
        rw [hone,hprod,mul_one]
      _ = _ := by
        simp only [map_add,map_mul]
        ring
  rw [hfactor,norm_mul,norm_conj,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul]

/-- The corrected same-sign branch now has the actual analytic all-pairs
comparison, with its step order inherited from the original residues. -/
theorem corrected_same_sign_residue_bound (u v : ZMod N) (hrel : u + 2 • v = 0)
    (horder : 10 ≤ max (addOrderOf u) (addOrderOf v)) (p q t : ℂ) :
    let A := Real.sqrt (normSq p + normSq q + normSq t)
    (∑ j : ZMod N, (N : ℝ)⁻¹ *
        ‖p + q * ZMod.stdAddChar (u*j) + t * ZMod.stdAddChar (v*j)‖) ≤
      A - (21/125:ℝ) *
        (normSq p*normSq q + normSq p*normSq t + normSq q*normSq t)/A^3 := by
  have hv := Erdos513.sameSignRelation_finite_step_order_at_least hrel horder
  have h := cyclic_sparse_residue_bound v hv (cj t) (cj p) (cj q)
  simp only [normSq_conj,norm_corrected_reflected_test u v _ hrel] at h
  have hsum : normSq t + normSq p + normSq q = normSq p + normSq q + normSq t := by ring
  have he : normSq t*normSq p + normSq t*normSq q + normSq p*normSq q =
      normSq p*normSq q + normSq p*normSq t + normSq q*normSq t := by ring
  simpa only [hsum,he] using h

end CyclicSparse

end Erdos513.CyclicSparseMoments
