/-
The relation-free all-pairs estimate of Section 8.1 (Howe--Huffman--Kohlmeyer--
Kruer, Hexagon 2611.00583v1) for three residues `0,u,v` of `ZMod N` with no
nonzero relation `m u+n v=0`, `max(|m|,|n|,|m+n|) ≤ 3`: the mean modulus of
the scalar test loses at least `21(AB+AC+BC)/125`. This discharges the
proposition `CyclicPeakEstimates.RelationFreeEstimate` without hypotheses.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0). New formalization
prepared with AI assistance.
-/
import Erdos513.CyclicRelationFreeMoments
import Erdos513.CyclicPeakEstimates

namespace Erdos513.CyclicRelationFree

open Complex CyclicPeakEstimates
local notation "cj" => (starRingEnd ℂ)

variable {N : ℕ} [NeZero N]

/-- Relation-freeness kills every mixed moment `χ_u^k χ_v^l`, `1 ≤ k+l ≤ 3`. -/
theorem uniform_pos_moments (u v : ZMod N) (h : RelationFree u v) (k l : ℕ)
    (h1 : 1 ≤ k + l) (h3 : k + l ≤ 3) :
    ∑ j : ZMod N, (((N : ℝ)⁻¹ : ℝ) : ℂ) *
      ((ZMod.stdAddChar (u * j)) ^ k * (ZMod.stdAddChar (v * j)) ^ l) = 0 := by
  have hne : (k : ZMod N) * u + (l : ZMod N) * v ≠ 0 := by
    have h0 := h (k : ℤ) (l : ℤ) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    simpa only [Int.cast_natCast] using h0
  rw [← Finset.mul_sum]
  simp only [CyclicPeakBasic.stdAddChar_pow_mul_pow]
  rw [CyclicPeakBasic.sum_stdAddChar_mul_eq_zero _ hne, mul_zero]

/-- Relation-freeness kills every mixed moment `conj(χ_u)^k χ_v^l`, `1 ≤ k,l ≤ 3`. -/
theorem uniform_neg_moments (u v : ZMod N) (h : RelationFree u v) (k l : ℕ)
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hl1 : 1 ≤ l) (hl3 : l ≤ 3) :
    ∑ j : ZMod N, (((N : ℝ)⁻¹ : ℝ) : ℂ) *
      ((cj (ZMod.stdAddChar (u * j))) ^ k * (ZMod.stdAddChar (v * j)) ^ l) = 0 := by
  have hne : -(k : ZMod N) * u + (l : ZMod N) * v ≠ 0 := by
    have h0 := h (-(k : ℤ)) (l : ℤ) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    simpa only [Int.cast_neg, Int.cast_natCast] using h0
  rw [← Finset.mul_sum]
  simp only [CyclicPeakBasic.conj_stdAddChar_pow_mul_pow]
  rw [CyclicPeakBasic.sum_stdAddChar_mul_eq_zero _ hne, mul_zero]

/-- The normalised relation-free bound for actual cyclic characters. -/
theorem cyclic_relation_free_mean_bound (u v : ZMod N) (h : RelationFree u v)
    (p q t : ℂ) (hpqt : normSq p + normSq q + normSq t = 1) :
    (∑ j : ZMod N, (N : ℝ)⁻¹ *
        ‖p + q * ZMod.stdAddChar (u * j) + t * ZMod.stdAddChar (v * j)‖) ≤
      1 - (21 / 125 : ℝ) *
        (normSq p * normSq q + normSq p * normSq t + normSq q * normSq t) :=
  CyclicRelationFreeMoments.weighted_relation_free_mean_bound (fun _ : ZMod N => (N : ℝ)⁻¹)
    (fun j => ZMod.stdAddChar (u * j)) (fun j => ZMod.stdAddChar (v * j))
    (by intro j; positivity) CyclicMoments.uniform_weight_sum
    (fun j => CyclicMoments.normSq_stdAddChar (u * j))
    (fun j => CyclicMoments.normSq_stdAddChar (v * j))
    (uniform_pos_moments u v h) (uniform_neg_moments u v h) p q t hpqt

/-- Section 8.1, relation-free all-pairs estimate (tex 388), for all complex
amplitudes including the zero vector. -/
theorem relationFreeEstimate : CyclicPeakEstimates.RelationFreeEstimate := by
  intro N _ u v h p q t
  have hQ : ∀ s X Y Z : ℝ,
      (21 / 125 : ℝ) * ((X / s) * (Y / s) + (X / s) * (Z / s) + (Y / s) * (Z / s)) =
        (21 / 125 : ℝ) * (X * Y + X * Z + Y * Z) / s ^ 2 := by
    intro s X Y Z
    by_cases hs : s = 0
    · subst hs
      simp
    · field_simp
  have key := CyclicPeakBasic.homogenize_three (fun _ : ZMod N => (N : ℝ)⁻¹)
    (fun _ => (1 : ℂ)) (fun j => ZMod.stdAddChar (u * j)) (fun j => ZMod.stdAddChar (v * j))
    (fun X Y Z => (21 / 125 : ℝ) * (X * Y + X * Z + Y * Z)) hQ
    (by
      intro p q t hpqt
      simpa only [mul_one] using cyclic_relation_free_mean_bound u v h p q t hpqt)
    p q t
  simpa only [mul_one] using key

end Erdos513.CyclicRelationFree
