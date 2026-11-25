/-
Exact coefficient arithmetic for the sparse all-pairs comparison in Section 8
of Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.CyclicLoss

namespace Erdos513.CyclicComparisons

/-- The quartic controlling the sparse moment ratio is nonnegative on `s≥−1`.
The three intervals give explicit nonnegative decompositions. -/
theorem sparse_quartic_nonneg {s : ℝ} (hs : -1 ≤ s) :
    0 ≤ 17 * s ^ 4 + 54 * s ^ 3 + 15 * s ^ 2 - 30 * s + 9 := by
  by_cases hneg : s ≤ 0
  · have he : 17 * s ^ 4 + 54 * s ^ 3 + 15 * s ^ 2 - 30 * s + 9 =
        17 * s ^ 4 + (1 + s) * (9 - 39 * s) + 54 * s ^ 2 * (1 + s) := by ring
    rw [he]
    have h1 : 0 ≤ 1 + s := by linarith
    have h2 : 0 ≤ 9 - 39 * s := by linarith
    positivity
  · have hs0 : 0 ≤ s := le_of_not_ge hneg
    by_cases hsmall : s ≤ 1 / 2
    · have he : 17 * s ^ 4 + 54 * s ^ 3 + 15 * s ^ 2 - 30 * s + 9 =
          17 * s ^ 4 + (s - 1 / 3) ^ 2 * (54 * s + 51) + (10 / 3 - 2 * s) := by ring
      rw [he]
      have htail : 0 ≤ 10 / 3 - 2 * s := by linarith
      positivity
    · have ht : 0 ≤ s - 1 / 2 := by linarith
      have he : 17 * s ^ 4 + 54 * s ^ 3 + 15 * s ^ 2 - 30 * s + 9 =
          17 * s ^ 4 + 54 * (s - 1 / 2) ^ 3 + 96 * (s - 1 / 2) ^ 2 +
            (51 / 2) * (s - 1 / 2) + 9 / 2 := by ring
      rw [he]
      positivity

theorem sparse_single_ratio_le {u : ℝ} (hu : 0 ≤ u) :
    3 * u ^ 2 * (u + 2) / (1 + u + u ^ 2) ^ 2 ≤ (17 / 16 : ℝ) := by
  have hden : 0 < (1 + u + u ^ 2) ^ 2 := by positivity
  apply (div_le_iff₀ hden).2
  have h := sparse_quartic_nonneg (s := u - 1) (by linarith)
  nlinarith

/-- The first sparse-ratio bound is an exact squared-difference inequality. -/
theorem sparse_ratio_le_single {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    3 * u ^ 2 * (u + 2) * v /
        ((1 + (1 + u ^ 2) * v) * (1 + u ^ 2 + u ^ 2 * v)) ≤
      3 * u ^ 2 * (u + 2) / (1 + u + u ^ 2) ^ 2 := by
  have hD : 0 < (1 + (1 + u ^ 2) * v) * (1 + u ^ 2 + u ^ 2 * v) := by positivity
  have hK : 0 < (1 + u + u ^ 2) ^ 2 := by positivity
  apply (div_le_div_iff₀ hD hK).2
  have he : (1 + (1 + u ^ 2) * v) * (1 + u ^ 2 + u ^ 2 * v) -
      v * (1 + u + u ^ 2) ^ 2 = (1 + u ^ 2) * (1 - u * v) ^ 2 := by ring
  have hd : 0 ≤ (1 + (1 + u ^ 2) * v) * (1 + u ^ 2 + u ^ 2 * v) -
      v * (1 + u + u ^ 2) ^ 2 := by rw [he]; positivity
  have hn : 0 ≤ 3 * u ^ 2 * (u + 2) := by positivity
  have h := mul_nonneg hn hd
  nlinarith only [h]

/-- The complete sparse coefficient ratio bound, including zero parameters. -/
theorem sparse_ratio_le_seventeen_sixteenths {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    3 * u ^ 2 * (u + 2) * v /
        ((1 + (1 + u ^ 2) * v) * (1 + u ^ 2 + u ^ 2 * v)) ≤ (17 / 16 : ℝ) :=
  (sparse_ratio_le_single hu hv).trans (sparse_single_ratio_le hu)

/-- A rational lower bound for H at the worst permitted sparse moment ratio. -/
theorem lossFactor_seventeen_sixteenths_ge :
    (21 / 250 : ℝ) ≤ CyclicLoss.lossFactor (17 / 16) := by
  have hs : 0 ≤ Real.sqrt (1 + (17 / 16 : ℝ)) := Real.sqrt_nonneg _
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 + 17 / 16)
  have hroot : Real.sqrt (1 + (17 / 16 : ℝ)) ≤ 23 / 16 := by
    nlinarith [sq_nonneg (Real.sqrt (1 + (17 / 16 : ℝ)) - 23 / 16)]
  have hden : 2 * (1 + Real.sqrt (1 + (17 / 16 : ℝ))) ^ 2 ≤
      2 * (1 + (23 / 16 : ℝ)) ^ 2 := by nlinarith
  calc
    (21 / 250 : ℝ) ≤ 1 / (2 * (1 + (23 / 16 : ℝ)) ^ 2) := by norm_num
    _ ≤ CyclicLoss.lossFactor (17 / 16) :=
      one_div_le_one_div_of_le (by positivity) hden

theorem lossFactor_ge_of_le_seventeen_sixteenths {t : ℝ} (ht : t ≤ 17 / 16) :
    (21 / 250 : ℝ) ≤ CyclicLoss.lossFactor t :=
  lossFactor_seventeen_sixteenths_ge.trans (CyclicLoss.lossFactor_antitone ht)

/-- The sparse moment-ratio bound gives the claimed all-pairs coefficient in
an arbitrary finite probability law. The real moment inequality is explicit. -/
theorem weighted_loss_of_sparse_moment_bound {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hz : ∀ i, -1 ≤ z i) (hmean : ∑ i, w i * z i = 0)
    (hmoment : (∑ i, w i * (z i) ^ 3) ≤ (17 / 16 : ℝ) * (∑ i, w i * (z i) ^ 2)) :
    (21 / 250 : ℝ) * (∑ i, w i * (z i) ^ 2) ≤
      1 - ∑ i, w i * Real.sqrt (1 + z i) := by
  have hv : 0 ≤ ∑ i, w i * (z i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  by_cases hv0 : ∑ i, w i * (z i) ^ 2 = 0
  · rw [hv0, mul_zero]
    exact CyclicLoss.weighted_loss_nonneg w z hw hw1 hz hmean
  · have hvpos : 0 < ∑ i, w i * (z i) ^ 2 := lt_of_le_of_ne hv (Ne.symm hv0)
    have hratio := (div_le_iff₀ hvpos).2 hmoment
    have hH := lossFactor_ge_of_le_seventeen_sixteenths hratio
    have h := mul_le_mul_of_nonneg_left hH hv
    have hJ := CyclicLoss.weighted_jensen_loss w z hw hw1 hz hmean
    have h' : (21 / 250 : ℝ) * (∑ i, w i * (z i) ^ 2) ≤
        (∑ i, w i * (z i) ^ 2) * CyclicLoss.lossFactor
          ((∑ i, w i * (z i) ^ 3) / (∑ i, w i * (z i) ^ 2)) := by
      simpa only [mul_comm] using h
    exact h'.trans hJ

end Erdos513.CyclicComparisons
