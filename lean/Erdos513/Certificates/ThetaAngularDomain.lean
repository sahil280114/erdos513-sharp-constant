import Erdos513.Certificates.ThetaAngularCover

/-! Section 4 angular-sign certificate. These proposed integer enclosures and
graph equations are checked by Lean's kernel; the generator is untrusted.
Original formulas: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.ThetaAngular
open Erdos513.Certificates.IntervalKernel



structure BaseDomain (env : ℕ → ℝ) : Prop where
  qlo : 28010/100000 ≤ env 0
  qhi : env 0 ≤ 28040/100000
  tlo : 43450/100000 ≤ env 1
  thi : env 1 ≤ 43472/100000
  tails : ∀ i, 3 ≤ i → i < 9 → -(1/10^8:ℝ) ≤ env i ∧ env i ≤ 1/10^8
  zero : ∀ i, 11 ≤ i → env i = 0

theorem range_membership (env : ℕ → ℝ) (hd : BaseDomain env)
    (k : Fin 35) (hk : WithinLeaf k (env 2)) (i : ℕ) (hi : i < 11) :
    ((inputRange k i).1:ℝ) ≤ augment env k i ∧
      augment env k i ≤ ((inputRange k i).2:ℝ) := by
  by_cases h0 : i = 0
  · subst i
    norm_num [inputRange,augment]
    exact ⟨by linarith [hd.qlo],by linarith [hd.qhi]⟩
  by_cases h1 : i = 1
  · subst i
    norm_num [inputRange,augment]
    exact ⟨by linarith [hd.tlo],by linarith [hd.thi]⟩
  by_cases h2 : i = 2
  · subst i
    simpa [WithinLeaf,inputRange,augment] using hk
  by_cases hsmall : i < 9
  · have h := hd.tails i (by omega) hsmall
    have h9 : i ≠ 9 := by omega
    have h10 : i ≠ 10 := by omega
    norm_num [inputRange,augment,h0,h1,h2,hsmall,h9,h10]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  by_cases h9 : i = 9
  · subst i
    simp [inputRange,augment]
  have h10 : i = 10 := by omega
  subst i
  simp [inputRange,augment]

theorem leaf_input_enclosures (env : ℕ → ℝ) (hd : BaseDomain env)
    (k : Fin 35) (hk : WithinLeaf k (env 2)) :
    ∀ i, (inputs k i).Encl 60 (augment env k i) := by
  intro i
  by_cases hi : i < 11
  · have h := range_membership env hd k hk i hi
    exact RE.ratRangeCheck_sound 60 (inputs k i) _ _
      (input_ranges_checked k ⟨i,hi⟩) (augment env k i) h.1 h.2
  · have h9 : i ≠ 9 := by omega
    have h10 : i ≠ 10 := by omega
    have hz := hd.zero i (by omega)
    simpa [inputs,hi,augment,h9,h10,hz] using RE.ofInt_encl 60 0

theorem region_subset_unit (kind : Fin 7) {y : ℝ}
    (hy : ((regionRange kind).1:ℝ) ≤ y ∧ y ≤ ((regionRange kind).2:ℝ)) :
    y ∈ Set.Icc (0:ℝ) 1 := by
  fin_cases kind <;> norm_num [regionRange,regionRanges] at hy <;>
    constructor <;> linarith [hy.1,hy.2]

end Erdos513.Certificates.ThetaAngular
