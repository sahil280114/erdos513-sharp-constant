/-
Moments of the relation-free three-harmonic fluctuation in a finite
probability law, and the resulting normalised mean bound of Section 8.1
(Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1): `v₂=2(AB+AC+BC)`,
`m₃=12ABC`, `m₃/v₂≤2/3`, loss `21(AB+AC+BC)/125`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0). New formalization
prepared with AI assistance.
-/
import Erdos513.CyclicRelationFreeAlgebra

namespace Erdos513.CyclicRelationFreeMoments

open Complex CyclicRelationFreeAlgebra
local notation "cj" => (starRingEnd ℂ)

variable {ι : Type*} [Fintype ι]

/-- A vanishing complex mean annihilates the amplitude-scaled real part. -/
theorem weighted_re_mul_eq_zero (w : ι → ℝ) (m : ι → ℂ) (d : ℂ)
    (hm : ∑ i, (w i : ℂ) * m i = 0) : ∑ i, w i * (d * m i).re = 0 := by
  have he : ∑ i, (w i : ℂ) * (d * m i) = 0 := by
    calc
      _ = d * ∑ i, (w i : ℂ) * m i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hm, mul_zero]
  have h := congrArg Complex.re he
  rw [Complex.re_sum, Complex.zero_re] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.re_ofReal_mul]

/-- The first three real moments of the three-harmonic fluctuation, from unit
phases whose mixed moments of nonzero frequency vanish through degree three. -/
theorem weighted_two_phase_moments (w : ι → ℝ) (φ ψ : ι → ℂ) (a b c : ℂ)
    (hw1 : ∑ i, w i = 1) (hφ : ∀ i, normSq (φ i) = 1) (hψ : ∀ i, normSq (ψ i) = 1)
    (hpos : ∀ k l : ℕ, 1 ≤ k + l → k + l ≤ 3 →
      ∑ i, (w i : ℂ) * ((φ i) ^ k * (ψ i) ^ l) = 0)
    (hneg : ∀ k l : ℕ, 1 ≤ k → k ≤ 3 → 1 ≤ l → l ≤ 3 →
      ∑ i, (w i : ℂ) * ((cj (φ i)) ^ k * (ψ i) ^ l) = 0) :
    (∑ i, w i * (2 * (a * φ i + b * ψ i + c * (cj (φ i) * ψ i)).re)) = 0 ∧
    (∑ i, w i * (2 * (a * φ i + b * ψ i + c * (cj (φ i) * ψ i)).re) ^ 2) =
      2 * (normSq a + normSq b + normSq c) ∧
    (∑ i, w i * (2 * (a * φ i + b * ψ i + c * (cj (φ i) * ψ i)).re) ^ 3) =
      12 * (a * c * cj b).re := by
  have hp (d : ℂ) (k l : ℕ) (h1 : 1 ≤ k + l) (h3 : k + l ≤ 3) :
      ∑ i, w i * (d * ((φ i) ^ k * (ψ i) ^ l)).re = 0 :=
    weighted_re_mul_eq_zero w (fun i => (φ i) ^ k * (ψ i) ^ l) d (hpos k l h1 h3)
  have hn (d : ℂ) (k l : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hl1 : 1 ≤ l) (hl3 : l ≤ 3) :
      ∑ i, w i * (d * ((cj (φ i)) ^ k * (ψ i) ^ l)).re = 0 :=
    weighted_re_mul_eq_zero w (fun i => (cj (φ i)) ^ k * (ψ i) ^ l) d
      (hneg k l hk1 hk3 hl1 hl3)
  have p01 (d : ℂ) := hp d 0 1 (by norm_num) (by norm_num)
  have p02 (d : ℂ) := hp d 0 2 (by norm_num) (by norm_num)
  have p03 (d : ℂ) := hp d 0 3 (by norm_num) (by norm_num)
  have p10 (d : ℂ) := hp d 1 0 (by norm_num) (by norm_num)
  have p11 (d : ℂ) := hp d 1 1 (by norm_num) (by norm_num)
  have p12 (d : ℂ) := hp d 1 2 (by norm_num) (by norm_num)
  have p20 (d : ℂ) := hp d 2 0 (by norm_num) (by norm_num)
  have p21 (d : ℂ) := hp d 2 1 (by norm_num) (by norm_num)
  have p30 (d : ℂ) := hp d 3 0 (by norm_num) (by norm_num)
  have n11 (d : ℂ) := hn d 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n12 (d : ℂ) := hn d 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n13 (d : ℂ) := hn d 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n21 (d : ℂ) := hn d 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n22 (d : ℂ) := hn d 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n23 (d : ℂ) := hn d 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n31 (d : ℂ) := hn d 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n32 (d : ℂ) := hn d 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n33 (d : ℂ) := hn d 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsq : ∑ i, w i * (sqPos a b c (φ i) (ψ i)).re = 0 := by
    simp only [sqPos, add_re, mul_add, Finset.sum_add_distrib,
      p01, p02, p10, p11, p20, n11, n12, n21, n22, add_zero]
  have hcu : ∑ i, w i * (cuPos a b c (φ i) (ψ i)).re = 0 := by
    simp only [cuPos, add_re, mul_add, Finset.sum_add_distrib,
      p01, p02, p03, p10, p11, p12, p20, p21, p30,
      n11, n12, n13, n21, n22, n23, n31, n32, n33, add_zero]
  have q10 (d : ℂ) : ∑ i, w i * (d * φ i).re = 0 := by
    simpa only [pow_one, pow_zero, mul_one] using p10 d
  have q01 (d : ℂ) : ∑ i, w i * (d * ψ i).re = 0 := by
    simpa only [pow_one, pow_zero, one_mul] using p01 d
  have q11 (d : ℂ) : ∑ i, w i * (d * (cj (φ i) * ψ i)).re = 0 := by
    simpa only [pow_one] using n11 d
  refine ⟨?_, ?_, ?_⟩
  · have e (i : ι) : w i * (2 * (a * φ i + b * ψ i + c * (cj (φ i) * ψ i)).re) =
        2 * (w i * (a * φ i).re) + 2 * (w i * (b * ψ i).re) +
          2 * (w i * (c * (cj (φ i) * ψ i)).re) := by
      rw [add_re, add_re]
      ring
    simp only [e, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, q10, q01, q11]
    norm_num
  · have e (i : ι) : w i * (2 * (a * φ i + b * ψ i + c * (cj (φ i) * ψ i)).re) ^ 2 =
        w i * (2 * (normSq a + normSq b + normSq c)) +
          2 * (w i * (sqPos a b c (φ i) (ψ i)).re) := by
      rw [two_phase_square a b c (φ i) (ψ i) (hφ i) (hψ i)]
      ring
    simp only [e, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hw1, one_mul, ← Finset.mul_sum, hsq, mul_zero, add_zero]
  · have e (i : ι) : w i * (2 * (a * φ i + b * ψ i + c * (cj (φ i) * ψ i)).re) ^ 3 =
        w i * (12 * (a * c * cj b).re) + 2 * (w i * (cuPos a b c (φ i) (ψ i)).re) := by
      rw [two_phase_cube a b c (φ i) (ψ i) (hφ i) (hψ i)]
      ring
    simp only [e, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hw1, one_mul, ← Finset.mul_sum, hcu, mul_zero, add_zero]

/-- `m₃ ≤ (17/16) v₂` in the relation-free case (in fact `m₃/v₂ ≤ 2/3`). -/
theorem triangle_cubic_bound {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hS : A + B + C = 1) :
    12 * (A * B * C) ≤ (17 / 16 : ℝ) * (2 * (A * B + A * C + B * C)) := by
  have h9 : 9 * (A * B * C) ≤ (A * B + A * C + B * C) * (A + B + C) := by
    nlinarith [mul_nonneg hA (sq_nonneg (B - C)), mul_nonneg hB (sq_nonneg (A - C)),
      mul_nonneg hC (sq_nonneg (A - B))]
  rw [hS, mul_one] at h9
  have hE : 0 ≤ A * B + A * C + B * C :=
    add_nonneg (add_nonneg (mul_nonneg hA hB) (mul_nonneg hA hC)) (mul_nonneg hB hC)
  linarith

/-- The normalised relation-free comparison for two unit phases in a finite
probability law. -/
theorem weighted_relation_free_mean_bound (w : ι → ℝ) (φ ψ : ι → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hφ : ∀ i, normSq (φ i) = 1) (hψ : ∀ i, normSq (ψ i) = 1)
    (hpos : ∀ k l : ℕ, 1 ≤ k + l → k + l ≤ 3 →
      ∑ i, (w i : ℂ) * ((φ i) ^ k * (ψ i) ^ l) = 0)
    (hneg : ∀ k l : ℕ, 1 ≤ k → k ≤ 3 → 1 ≤ l → l ≤ 3 →
      ∑ i, (w i : ℂ) * ((cj (φ i)) ^ k * (ψ i) ^ l) = 0)
    (p q t : ℂ) (hpqt : normSq p + normSq q + normSq t = 1) :
    (∑ i, w i * ‖p + q * φ i + t * ψ i‖) ≤
      1 - (21 / 125 : ℝ) *
        (normSq p * normSq q + normSq p * normSq t + normSq q * normSq t) := by
  let a := cj p * q
  let b := cj p * t
  let c := cj q * t
  let z : ι → ℝ := fun i => 2 * (a * φ i + b * ψ i + c * (cj (φ i) * ψ i)).re
  have hzsq (i : ι) : 1 + z i = normSq (p + q * φ i + t * ψ i) := by
    rw [normSq_three_test p q t (φ i) (ψ i) (hφ i) (hψ i), hpqt]
  have hz : ∀ i, -1 ≤ z i := by
    intro i
    have h := normSq_nonneg (p + q * φ i + t * ψ i)
    rw [← hzsq] at h
    linarith
  have hsqrt (i : ι) : Real.sqrt (1 + z i) = ‖p + q * φ i + t * ψ i‖ := by
    rw [hzsq]
    exact (Complex.norm_def _).symm
  obtain ⟨h1, h2, h3⟩ := weighted_two_phase_moments w φ ψ a b c hw1 hφ hψ hpos hneg
  have hE : normSq a + normSq b + normSq c =
      normSq p * normSq q + normSq p * normSq t + normSq q * normSq t := by
    change normSq (cj p * q) + normSq (cj p * t) + normSq (cj q * t) = _
    rw [normSq_mul, normSq_mul, normSq_mul, normSq_conj, normSq_conj]
  have hT : (a * c * cj b).re = normSq p * normSq q * normSq t := by
    have hid : a * c * cj b = ((normSq p * normSq q * normSq t : ℝ) : ℂ) := by
      simp only [a, b, c, ofReal_mul, normSq_eq_conj_mul_self, map_mul,
        starRingEnd_apply, star_star]
      ring
    rw [hid, ofReal_re]
  have hc := triangle_cubic_bound (normSq_nonneg p) (normSq_nonneg q) (normSq_nonneg t) hpqt
  have hm : (∑ i, w i * (z i) ^ 3) ≤ (17 / 16 : ℝ) * (∑ i, w i * (z i) ^ 2) := by
    change (∑ i, w i * (2 * (a * φ i + b * ψ i + c * (cj (φ i) * ψ i)).re) ^ 3) ≤
      (17 / 16 : ℝ) * (∑ i, w i * (2 * (a * φ i + b * ψ i + c * (cj (φ i) * ψ i)).re) ^ 2)
    rw [h3, h2, hE, hT]
    exact hc
  have h := CyclicComparisons.weighted_loss_of_sparse_moment_bound w z hw hw1 hz h1 hm
  change (21 / 250 : ℝ) *
      (∑ i, w i * (2 * (a * φ i + b * ψ i + c * (cj (φ i) * ψ i)).re) ^ 2) ≤ _ at h
  rw [h2, hE] at h
  simp only [hsqrt] at h
  linarith

end Erdos513.CyclicRelationFreeMoments
