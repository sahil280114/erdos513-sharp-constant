import Erdos513.Certificates.SpectralWindowCover

/-! Real input-enclosure interpretation of the angular-window certificates.
The two norm bounds are proposed leaf constants. Their correctness is proved
by separate positive output tests, rather than assumed in this domain. -/

namespace Erdos513.Certificates.SpectralWindows
open Erdos513.Certificates.IntervalKernel

structure BaseDomain (env : ℕ → ℝ) : Prop where
  qlo : 28010/100000 ≤ env 0
  qhi : env 0 ≤ 28040/100000
  tlo : 43450/100000 ≤ env 1
  thi : env 1 ≤ 43472/100000
  x : env 2 = 1
  tails : ∀ i, 4 ≤ i → i < 34 → -(1/10^12:ℝ) ≤ env i ∧ env i ≤ 1/10^12
  zero : ∀ i, 37 ≤ i → env i = 0

theorem range_membership (env : ℕ → ℝ) (hd : BaseDomain env)
    (k : Fin 11) (hk : WithinLeaf k (env 3)) (i : ℕ) (hi : i < 37) :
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
    simp [inputRange,augment,hd.x]
  by_cases h3 : i = 3
  · subst i
    simpa [WithinLeaf,inputRange,augment] using hk
  by_cases hsmall : i < 34
  · have h := hd.tails i (by omega) hsmall
    have h34 : i ≠ 34 := by omega
    have h35 : i ≠ 35 := by omega
    have h36 : i ≠ 36 := by omega
    norm_num [inputRange,augment,h0,h1,h2,h3,hsmall,h34,h35,h36]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  by_cases h34 : i = 34
  · subst i
    simp [inputRange,augment]
  by_cases h35 : i = 35
  · subst i
    simp [inputRange,augment]
  have h36 : i = 36 := by omega
  subst i
  simp [inputRange,augment]

theorem leaf_input_enclosures (env : ℕ → ℝ) (hd : BaseDomain env)
    (k : Fin 11) (hk : WithinLeaf k (env 3)) :
    ∀ i, (inputs k i).Encl 60 (augment env k i) := by
  intro i
  by_cases hi : i < 37
  · have h := range_membership env hd k hk i hi
    exact RE.ratRangeCheck_sound 60 (inputs k i) _ _
      (input_ranges_checked k ⟨i,hi⟩) (augment env k i) h.1 h.2
  · have h34 : i ≠ 34 := by omega
    have h35 : i ≠ 35 := by omega
    have h36 : i ≠ 36 := by omega
    have hz := hd.zero i (by omega)
    simpa [inputs,hi,augment,h34,h35,h36,hz] using RE.ofInt_encl 60 0

theorem window_subset_unit (kind : Window) {y : ℝ}
    (hy : ((windowRange kind).1:ℝ) ≤ y ∧ y ≤ ((windowRange kind).2:ℝ)) :
    y ∈ Set.Icc (0:ℝ) 1 := by
  cases kind <;> norm_num [windowRange] at hy <;>
    constructor <;> linarith [hy.1,hy.2]

end Erdos513.Certificates.SpectralWindows
