import Mathlib.Order.Monotone.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumOverResidueClass
import Mathlib.Tactic

/-!
# Gap-sequence classification and arbitrarily late near-equal blocks

This file formalizes the sequence-theoretic implications used in Section 5 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.  It takes the three
forbidden local patterns as hypotheses; their analytic exclusion is a separate
proof obligation.  The discrete dichotomy takes natural-valued gaps, with no
positivity premise needed.  The reciprocal-series results take positive
real-valued gaps and an explicit nonsummability premise.
-/

namespace Erdos513

/-- A late strict peak is forbidden. -/
def NoLatePeak (d : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ n, K ≤ n → ¬ (d n < d (n + 1) ∧ d (n + 2) < d (n + 1))

/-- A late equal pair followed by a decrease is forbidden. -/
def NoLateFlatDrop (d : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ n, K ≤ n → ¬ (d n = d (n + 1) ∧ d (n + 2) < d (n + 1))

/-- The reflected equal-pair exclusion forbids an increase followed by equality. -/
def NoLateRiseFlat (d : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ n, K ≤ n → ¬ (d n < d (n + 1) ∧ d (n + 1) = d (n + 2))

theorem descent_propagates_backwards {d : ℕ → ℕ} {K n : ℕ}
    (hpeak : NoLatePeak d K) (hflat : NoLateFlatDrop d K)
    (hn : K ≤ n) (hd : d (n + 2) < d (n + 1)) :
    d (n + 1) < d n := by
  have hp := hpeak n hn
  have hf := hflat n hn
  omega

/-- A late descent forces a quantitatively long preceding chain of strict descents. -/
theorem descent_chain_bound {d : ℕ → ℕ} {K : ℕ}
    (hpeak : NoLatePeak d K) (hflat : NoLateFlatDrop d K) (m : ℕ)
    (hd : d (K + m + 1) < d (K + m)) :
    d (K + m + 1) + (m + 1) ≤ d K := by
  induction m with
  | zero => simpa using hd
  | succ m ih =>
      have hp : d (K + m + 1) < d (K + m) := by
        apply descent_propagates_backwards hpeak hflat (by omega)
        simpa [Nat.add_assoc] using hd
      have hb := ih hp
      simp only [Nat.add_assoc] at hd hb ⊢
      omega

/-- An explicit threshold after which no descent is possible. -/
theorem eventually_nondecreasing_of_forbidden_patterns {d : ℕ → ℕ} {K : ℕ}
    (hpeak : NoLatePeak d K) (hflat : NoLateFlatDrop d K) :
    ∀ n, K + d K ≤ n → d n ≤ d (n + 1) := by
  intro n hn
  by_contra h
  have hd : d (n + 1) < d n := by omega
  have hK : K ≤ n := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  have hb := descent_chain_bound hpeak hflat m hd
  omega

/-- After the nondecreasing threshold, any one increase propagates forever. -/
theorem increase_propagates_forward {d : ℕ → ℕ} {K n : ℕ}
    (hpeak : NoLatePeak d K) (hflat : NoLateFlatDrop d K)
    (hrise : NoLateRiseFlat d K) (hn : K + d K ≤ n)
    (hi : d n < d (n + 1)) :
    d (n + 1) < d (n + 2) := by
  have hm : d (n + 1) ≤ d (n + 2) := by
    simpa [Nat.add_assoc] using
      eventually_nondecreasing_of_forbidden_patterns hpeak hflat (n + 1) (by omega)
  have hh := hrise n (by omega)
  omega

/-- The exact eventual dichotomy used in the manuscript's universal reduction. -/
theorem eventually_constant_or_strictlyIncreasing {d : ℕ → ℕ} {K : ℕ}
    (hpeak : NoLatePeak d K) (hflat : NoLateFlatDrop d K)
    (hrise : NoLateRiseFlat d K) :
    ∃ N, K ≤ N ∧
      ((∀ j, d (N + j) = d N) ∨ StrictMono (fun j => d (N + j))) := by
  classical
  let B := K + d K
  have hm := eventually_nondecreasing_of_forbidden_patterns hpeak hflat
  by_cases hex : ∃ n, B ≤ n ∧ d n < d (n + 1)
  · obtain ⟨n, hn, hi⟩ := hex
    refine ⟨n, by dsimp [B] at hn; omega, Or.inr ?_⟩
    apply strictMono_nat_of_lt_succ
    intro j
    have hj : d (n + j) < d (n + j + 1) := by
      induction j with
      | zero => simpa using hi
      | succ j ih =>
          have h := increase_propagates_forward hpeak hflat hrise
            (n := n + j) (by dsimp [B] at hn; omega) ih
          simpa [Nat.add_assoc] using h
    simpa [Nat.add_assoc] using hj
  · refine ⟨B, by dsimp [B]; omega, Or.inl ?_⟩
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        have heq : d (B + j) = d (B + j + 1) := by
          have hle := hm (B + j) (by dsimp [B]; omega)
          have hnot : ¬ d (B + j) < d (B + j + 1) := by
            intro hlt
            exact hex ⟨B + j, by omega, hlt⟩
          omega
        simpa [Nat.add_assoc] using heq.symm.trans ih

/-- A divergent sum of nonnegative plateau lengths and a uniform product bound
force divergence of the reciprocal-gap series.  The analytic plateau estimate
is represented explicitly by `hbound`. -/
theorem nonsummable_reciprocal_of_plateau_bound {d Δ : ℕ → ℝ}
    (hpos : ∀ n, 0 < d n) (hΔ : ∀ n, 0 ≤ Δ n)
    (hdiv : ¬ Summable Δ) {C : ℝ} (hbound : ∀ n, d n * Δ n ≤ C) :
    ¬ Summable (fun n => 1 / d n) := by
  intro hs
  apply hdiv
  apply Summable.of_nonneg_of_le hΔ _ (Summable.mul_left C hs)
  intro n
  have hd : Δ n ≤ C / d n := (le_div_iff₀ (hpos n)).2 (by
    simpa only [mul_comm] using hbound n)
  simpa only [div_eq_mul_inv, one_mul] using hd

/-- Divergence of the reciprocal series forces arbitrarily late finite blocks
whose successive growth ratios are at most any prescribed `q > 1`.

The result is stated for positive real sequences, so it also applies to the
natural-number gap sequence after coercion. -/
theorem nonsummable_reciprocal_nearEqual_blocks {d : ℕ → ℝ}
    (hmono : Monotone d) (hpos : ∀ n, 0 < d n)
    (hdiv : ¬ Summable (fun n => 1 / d n))
    {q : ℝ} (hq : 1 < q) {L : ℕ} (hL : 0 < L) (K : ℕ) :
    ∃ N, K ≤ N ∧ ∀ i, i < L → d (N + i + 1) ≤ q * d (N + i) := by
  classical
  by_contra h
  push Not at h
  let : NeZero L := ⟨Nat.ne_of_gt hL⟩
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let f : ℕ → ℝ := fun n => 1 / d (n + K)
  have hf : Antitone f := by
    intro a b hab
    exact one_div_le_one_div_of_le (hpos (a + K))
      (hmono (Nat.add_le_add_right hab K))
  have hseq : Summable (fun n => f (L * n)) := by
    apply summable_of_ratio_norm_eventually_le
      (show 1 / q < 1 from (div_lt_one hq0).2 hq)
    apply Filter.Eventually.of_forall
    intro n
    obtain ⟨i, hi, hg⟩ := h (L * n + K) (by omega)
    have hbefore : d (L * n + K) ≤ d (L * n + K + i) :=
      hmono (by omega)
    have hafter : d (L * n + K + i + 1) ≤ d (L * (n + 1) + K) := by
      apply hmono
      simp only [Nat.mul_add, Nat.mul_one]
      omega
    have hstep : q * d (L * n + K) < d (L * (n + 1) + K) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbefore hq0.le)
        (lt_of_lt_of_le hg hafter)
    change ‖1 / d (L * (n + 1) + K)‖ ≤
      (1 / q) * ‖1 / d (L * n + K)‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr (hpos _)), abs_of_pos (one_div_pos.mpr (hpos _))]
    calc
      1 / d (L * (n + 1) + K) ≤ 1 / (q * d (L * n + K)) :=
        one_div_le_one_div_of_le (mul_pos hq0 (hpos _)) hstep.le
      _ = (1 / q) * (1 / d (L * n + K)) := by
        simp [one_div, mul_inv_rev, mul_comm]
  have hind : Summable ({n : ℕ | (n : ZMod L) = 0}.indicator f) := by
    simpa using (summable_indicator_mod_iff_summable L 0 f).2 (by simpa using hseq)
  have hfull : Summable f := (summable_indicator_mod_iff hf (0 : ZMod L)).1 hind
  exact hdiv ((summable_nat_add_iff K).1 hfull)

/-- The `1 + ε` formulation used when selecting the long block of increasing gaps. -/
theorem nonsummable_reciprocal_nearEqual_blocks_epsilon {d : ℕ → ℝ}
    (hmono : Monotone d) (hpos : ∀ n, 0 < d n)
    (hdiv : ¬ Summable (fun n => 1 / d n))
    {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 0 < L) (K : ℕ) :
    ∃ N, K ≤ N ∧ ∀ i, i < L → d (N + i + 1) ≤ (1 + ε) * d (N + i) :=
  nonsummable_reciprocal_nearEqual_blocks hmono hpos hdiv (by linarith) hL K

/-- The near-equal block result also applies when monotonicity starts only at
an explicitly given tail. -/
theorem nonsummable_reciprocal_nearEqual_blocks_of_monotone_tail {d : ℕ → ℝ}
    (K₀ : ℕ) (hmono : Monotone (fun n => d (n + K₀))) (hpos : ∀ n, 0 < d n)
    (hdiv : ¬ Summable (fun n => 1 / d n))
    {q : ℝ} (hq : 1 < q) {L : ℕ} (hL : 0 < L) (K : ℕ) :
    ∃ N, K ≤ N ∧ ∀ i, i < L → d (N + i + 1) ≤ q * d (N + i) := by
  have htail : ¬ Summable (fun n => 1 / d (n + K₀)) := by
    intro hs
    exact hdiv ((summable_nat_add_iff K₀).1 hs)
  obtain ⟨N, hN, hb⟩ := nonsummable_reciprocal_nearEqual_blocks
    hmono (fun n => hpos (n + K₀)) htail hq hL K
  refine ⟨N + K₀, by omega, ?_⟩
  intro i hi
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb i hi

end Erdos513
