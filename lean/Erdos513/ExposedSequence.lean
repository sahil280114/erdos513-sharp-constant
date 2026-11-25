/-
Maximal lifespans and consecutive transitions of exposed Taylor terms.
The upper-endpoint proof below adapts Tejasvi Singh Tomar's `exists_event`
argument from maximum-term-bound, tag v4, commit
2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1, under the Apache License 2.0.
Source: https://github.com/tejasvi/maximum-term-bound
The sequence construction formalizes the corresponding Section 5 reduction in
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
New adaptations prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.ExposedTies
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Erdos513.Analytic

open Filter Metric Topology Set

variable {f : ℂ → ℂ}

/-- An index maximal at both ends is maximal throughout the intervening interval. -/
theorem isMax_between (hf : Differentiable ℂ f) {a b ρ : ℝ} {n : ℕ}
    (ha : 0 < a) (hna : Mt51a.IsMax f a n) (hnb : Mt51a.IsMax f b n)
    (haρ : a ≤ ρ) (hρb : ρ ≤ b) : Mt51a.IsMax f ρ n := by
  by_cases hρa : ρ = a
  · simpa [hρa] using hna
  by_cases hρb' : ρ = b
  · simpa [hρb'] using hnb
  have haρ' : a < ρ := lt_of_le_of_ne haρ (Ne.symm hρa)
  have hρb'' : ρ < b := lt_of_le_of_ne hρb hρb'
  obtain ⟨k, hk⟩ := Mt51a.exists_isMax hf (ha.trans haρ') hna.1
  have hnk := Mt51a.isMax_mono ha haρ' hna hk
  have hkn := Mt51a.isMax_mono (ha.trans haρ') hρb'' hk hnb
  have hkn' : k = n := by omega
  simpa [hkn'] using hk

/-- In the open interval between two radii with the same active index, that
index is the only maximum term. -/
theorem isMax_unique_between {a b ρ : ℝ} {n k : ℕ}
    (ha : 0 < a) (hna : Mt51a.IsMax f a n) (hnb : Mt51a.IsMax f b n)
    (haρ : a < ρ) (hρb : ρ < b) (hk : Mt51a.IsMax f ρ k) : k = n := by
  have hnk := Mt51a.isMax_mono ha haρ hna hk
  have hkn := Mt51a.isMax_mono (ha.trans haρ) hρb hk hnb
  omega

/-- Every active index has a final radius of activity and an upper-index
neighbour there. The endpoint may equal the starting radius when the input
index is already the lower member of a tie. -/
theorem exists_last_transition (hf : Mt51a.IsTranscendentalEntire f)
    {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : Mt51a.IsMax f r n) :
    ∃ R : ℝ, ∃ m : ℕ, r ≤ R ∧ n < m ∧
      Mt51a.IsMax f R n ∧ Mt51a.IsMax f R m ∧
      (∀ ρ ∈ Icc r R, Mt51a.IsMax f ρ n) ∧
      (∀ ρ ∈ Ioo r R, ∀ k, Mt51a.IsMax f ρ k → k = n) ∧
      (∀ ρ, R < ρ → ¬ Mt51a.IsMax f ρ n) := by
  classical
  let J := {ρ : ℝ | r ≤ ρ ∧ ∀ j, Mt51a.term f ρ j ≤ Mt51a.term f ρ n}
  have hJne : J.Nonempty := ⟨r, le_rfl, hn.2⟩
  have hJclosed : IsClosed J := by
    have heq : J = Ici r ∩ ⋂ j, {ρ : ℝ | Mt51a.term f ρ j ≤ Mt51a.term f ρ n} := by
      ext ρ
      simp [J]
    rw [heq]
    exact isClosed_Ici.inter (isClosed_iInter fun j =>
      isClosed_le (Mt51a.continuous_term j) (Mt51a.continuous_term n))
  have hJbdd : BddAbove J := by
    obtain ⟨B, hB⟩ := Mt51a.bddAbove_isMax hf n
    exact ⟨B, fun ρ hρ => hB ⟨hr.trans_le hρ.1, hρ.2⟩⟩
  let R := sSup J
  have hRJ : R ∈ J := hJclosed.csSup_mem hJne hJbdd
  have hrR : r ≤ R := hRJ.1
  have hR : 0 < R := hr.trans_le hrR
  have hnR : Mt51a.IsMax f R n := ⟨hn.1, hRJ.2⟩
  have hlast : ∀ ρ, R < ρ → ¬ Mt51a.IsMax f ρ n := by
    intro ρ hRρ hρn
    have hρJ : ρ ∈ J := ⟨hrR.trans hRρ.le, hρn.2⟩
    exact (not_le.mpr hRρ) (le_csSup hJbdd hρJ)
  have hup : ∃ m, n < m ∧ Mt51a.IsMax f R m := by
    by_contra hcon
    push Not at hcon
    obtain ⟨N, hN⟩ := Mt51a.exists_isMax hf.1 (by linarith : (0 : ℝ) < R + 1) hn.1
    have hstrict : ∀ k ∈ Finset.Ioc n N, Mt51a.term f R k < Mt51a.term f R n := by
      intro k hk
      have hnk : n < k := (Finset.mem_Ioc.mp hk).1
      exact Mt51a.not_isMax_lt hR hnR (fun h => hcon k hnk h)
    have hev : ∀ᶠ ρ in 𝓝 R,
        ∀ k ∈ Finset.Ioc n N, Mt51a.term f ρ k < Mt51a.term f ρ n := by
      rw [Finset.eventually_all]
      intro k hk
      exact (Mt51a.continuous_term k).continuousAt.eventually_lt
        (Mt51a.continuous_term n).continuousAt (hstrict k hk)
    have hev' : ∀ᶠ ρ in 𝓝[>] R,
        (∀ k ∈ Finset.Ioc n N, Mt51a.term f ρ k < Mt51a.term f ρ n) ∧
        ρ ∈ Ioo R (R + 1) :=
      (hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (by linarith))
    obtain ⟨ρ, hρk, hρ⟩ := hev'.exists
    obtain ⟨k, hk⟩ := Mt51a.exists_isMax hf.1 (hR.trans hρ.1) hn.1
    have hnk : n ≤ k := Mt51a.isMax_mono hR hρ.1 hnR hk
    have hkN : k ≤ N := Mt51a.isMax_mono (hR.trans hρ.1) hρ.2 hk hN
    have hkn : k ≠ n := by
      rintro rfl
      exact hlast ρ hρ.1 hk
    have hkI : k ∈ Finset.Ioc n N := Finset.mem_Ioc.mpr ⟨by omega, hkN⟩
    exact (not_le.mpr (hρk k hkI)) (hk.2 n)
  obtain ⟨m, hnm, hm⟩ := hup
  refine ⟨R, m, hrR, hnm, hnR, hm, ?_, ?_, hlast⟩
  · intro ρ hρ
    exact isMax_between hf.1 hr hn hnR hρ.1 hρ.2
  · intro ρ hρ k hk
    exact isMax_unique_between hr hn hnR hρ.1 hρ.2 hk

/-- At a given radius there is no increasing triple of maximum-term indices. -/
def NoTripleMaxAt (f : ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ a b c : ℕ, a < b → b < c →
    ¬ (Mt51a.IsMax f r a ∧ Mt51a.IsMax f r b ∧ Mt51a.IsMax f r c)

theorem noTripleMaxAt_of_cap (hf : Mt51a.IsTranscendentalEntire f)
    {r C : ℝ} (hr : 0 < r) (hC : C < Real.sqrt 3)
    (hcap : Mt51a.maxModulus f r ≤ C * Mt51a.maxTerm f r) : NoTripleMaxAt f r := by
  intro a b c hab hbc
  exact not_three_distinct_isMax hf hr hC hcap hab.ne (hab.trans hbc).ne hbc.ne

/-- An upper member of a starting tie has a strictly later final transition,
provided triple ties are excluded at the starting radius. -/
theorem exists_next_transition_of_lower_tie (hf : Mt51a.IsTranscendentalEntire f)
    {r : ℝ} (hr : 0 < r) {l n : ℕ} (hln : l < n)
    (hl : Mt51a.IsMax f r l) (hn : Mt51a.IsMax f r n)
    (hthree : NoTripleMaxAt f r) :
    ∃ R : ℝ, ∃ m : ℕ, r < R ∧ n < m ∧
      Mt51a.IsMax f R n ∧ Mt51a.IsMax f R m ∧
      (∀ ρ ∈ Icc r R, Mt51a.IsMax f ρ n) ∧
      (∀ ρ ∈ Ioo r R, ∀ k, Mt51a.IsMax f ρ k → k = n) ∧
      (∀ ρ, R < ρ → ¬ Mt51a.IsMax f ρ n) := by
  obtain ⟨R, m, hrR, hnm, hnR, hmR, hinter, huniq, hlast⟩ := exists_last_transition hf hr hn
  have hlt : r < R := by
    by_contra h
    have heq : R = r := le_antisymm (not_lt.mp h) hrR
    subst R
    exact hthree l n m hln hnm ⟨hl, hn, hmR⟩
  exact ⟨R, m, hlt, hnm, hnR, hmR, hinter, huniq, hlast⟩

/-- A known ordered tie is the complete set of active indices when triple ties
are excluded. -/
theorem isMax_iff_eq_pair_of_noTriple {r : ℝ} {a b : ℕ}
    (hab : a < b) (ha : Mt51a.IsMax f r a) (hb : Mt51a.IsMax f r b)
    (hthree : NoTripleMaxAt f r) (k : ℕ) :
    Mt51a.IsMax f r k ↔ k = a ∨ k = b := by
  constructor
  · intro hk
    by_contra h
    have hka : k ≠ a := fun he => h (Or.inl he)
    have hkb : k ≠ b := fun he => h (Or.inr he)
    by_cases hlow : k < a
    · exact hthree k a b hlow hab ⟨hk, ha, hb⟩
    by_cases hmid : k < b
    · exact hthree a k b (by omega) hmid ⟨ha, hk, hb⟩
    · exact hthree a b k hab (by omega) ⟨ha, hb, hk⟩
  · rintro (rfl | rfl)
    · exact ha
    · exact hb

/-- An exposed transition at or beyond a prescribed starting radius. -/
structure TransitionState (f : ℂ → ℂ) (R₀ : ℝ) where
  radius : ℝ
  lower : ℕ
  upper : ℕ
  radius_pos : 0 < radius
  base_le_radius : R₀ ≤ radius
  index_lt : lower < upper
  isMax_lower : Mt51a.IsMax f radius lower
  isMax_upper : Mt51a.IsMax f radius upper

theorem nonempty_transitionState (hf : Mt51a.IsTranscendentalEntire f) (R₀ : ℝ) :
    Nonempty (TransitionState f R₀) := by
  obtain ⟨r₀, r₁, hbase, hpos, _, n₀, n₁, n₂, h01, _, h0, h1, _, _⟩ :=
    Mt51a.exists_event hf R₀
  exact ⟨⟨r₀, n₀, n₁, hpos, hbase, h01, h0, h1⟩⟩

/-- The successor of a transition retains its upper index as the next lower
index, with a positive-length interval of unique activity in between. -/
theorem exists_successor_transitionState (hf : Mt51a.IsTranscendentalEntire f) {R₀ : ℝ}
    (hthree : ∀ r, R₀ ≤ r → NoTripleMaxAt f r) (s : TransitionState f R₀) :
    ∃ t : TransitionState f R₀, s.radius < t.radius ∧ t.lower = s.upper ∧
      (∀ ρ ∈ Icc s.radius t.radius, Mt51a.IsMax f ρ s.upper) ∧
      (∀ ρ ∈ Ioo s.radius t.radius, ∀ k, Mt51a.IsMax f ρ k → k = s.upper) ∧
      (∀ ρ, t.radius < ρ → ¬ Mt51a.IsMax f ρ s.upper) := by
  obtain ⟨R, m, hsR, hnm, hnR, hmR, hinter, huniq, hlast⟩ :=
    exists_next_transition_of_lower_tie hf s.radius_pos s.index_lt s.isMax_lower
      s.isMax_upper (hthree s.radius s.base_le_radius)
  let t : TransitionState f R₀ :=
    ⟨R, s.upper, m, s.radius_pos.trans hsR, s.base_le_radius.trans hsR.le, hnm, hnR, hmR⟩
  exact ⟨t, hsR, rfl, hinter, huniq, hlast⟩

/-- Strictly increasing active indices cannot remain on a bounded increasing
sequence of positive radii. The proof compares with one maximum at a larger
fixed radius. -/
theorem exposed_radii_tendsto_atTop (hf : Mt51a.IsTranscendentalEntire f)
    (R : ℕ → ℝ) (N : ℕ → ℕ) (hRpos : ∀ j, 0 < R j) (hRmono : Monotone R)
    (hN : StrictMono N) (hactive : ∀ j, Mt51a.IsMax f (R j) (N j)) :
    Tendsto R atTop atTop := by
  have hNj : ∀ j, j ≤ N j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
        have hi := hN (Nat.lt_succ_self j)
        simp only [Nat.succ_eq_add_one] at hi ⊢
        omega
  apply hRmono.tendsto_atTop_atTop_iff.2
  intro B
  let R' := max (B + 1) 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBR' : B < R' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨m, hm⟩ := Mt51a.exists_isMax hf.1 hR' (hactive 0).1
  refine ⟨m + 1, ?_⟩
  by_contra h
  have hsmall : R (m + 1) < R' := (lt_of_not_ge h).trans hBR'
  have hidx := Mt51a.isMax_mono (hRpos (m + 1)) hsmall (hactive (m + 1)) hm
  have hlarge := hNj (m + 1)
  omega

/-- A complete consecutive exposed-transition sequence above a prescribed
radius, assuming only exclusion of triple ties there. -/
theorem exists_consecutive_exposed_sequence (hf : Mt51a.IsTranscendentalEntire f)
    (R₀ : ℝ) (hthree : ∀ r, R₀ ≤ r → NoTripleMaxAt f r) :
    ∃ (R : ℕ → ℝ) (N : ℕ → ℕ),
      (∀ j, R₀ ≤ R j ∧ 0 < R j) ∧ StrictMono R ∧ StrictMono N ∧
      Tendsto R atTop atTop ∧
      (∀ j k, Mt51a.IsMax f (R j) k ↔ k = N j ∨ k = N (j + 1)) ∧
      (∀ j ρ, ρ ∈ Icc (R j) (R (j + 1)) → Mt51a.IsMax f ρ (N (j + 1))) ∧
      (∀ j ρ, ρ ∈ Ioo (R j) (R (j + 1)) →
        ∀ k, Mt51a.IsMax f ρ k → k = N (j + 1)) := by
  classical
  obtain ⟨s₀⟩ := nonempty_transitionState hf R₀
  choose step hstep using (fun s : TransitionState f R₀ =>
    exists_successor_transitionState hf hthree s)
  let S : ℕ → TransitionState f R₀ := fun j => step^[j] s₀
  have hsucc (j : ℕ) : S (j + 1) = step (S j) := by
    exact Function.iterate_succ_apply' step j s₀
  let R : ℕ → ℝ := fun j => (S j).radius
  let N : ℕ → ℕ := fun j => (S j).lower
  have hupper (j : ℕ) : N (j + 1) = (S j).upper := by
    change (S (j + 1)).lower = (S j).upper
    rw [hsucc]
    exact (hstep (S j)).2.1
  have hR : StrictMono R := by
    apply strictMono_nat_of_lt_succ
    intro j
    change (S j).radius < (S (j + 1)).radius
    rw [hsucc]
    exact (hstep (S j)).1
  have hN : StrictMono N := by
    apply strictMono_nat_of_lt_succ
    intro j
    rw [hupper]
    exact (S j).index_lt
  have hactive (j : ℕ) : Mt51a.IsMax f (R j) (N j) := (S j).isMax_lower
  refine ⟨R, N, (fun j => ⟨(S j).base_le_radius, (S j).radius_pos⟩), hR, hN,
    exposed_radii_tendsto_atTop hf R N (fun j => (S j).radius_pos) hR.monotone hN hactive,
    ?_, ?_, ?_⟩
  · intro j k
    rw [hupper]
    exact isMax_iff_eq_pair_of_noTriple (S j).index_lt (S j).isMax_lower (S j).isMax_upper
      (hthree (S j).radius (S j).base_le_radius) k
  · intro j ρ hρ
    rw [hupper]
    have hi := (hstep (S j)).2.2.1
    apply hi ρ
    simpa only [R, hsucc] using hρ
  · intro j ρ hρ k hk
    rw [hupper]
    have hi := (hstep (S j)).2.2.2.1
    apply hi ρ _ k hk
    simpa only [R, hsucc] using hρ

/-- The actual eventual normalized cap supplies the no-triple hypothesis of
the consecutive sequence theorem. -/
theorem exists_consecutive_exposed_sequence_of_cap (hf : Mt51a.IsTranscendentalEntire f)
    {R₀ C : ℝ} (hR₀ : 0 < R₀) (hC : C < Real.sqrt 3)
    (hcap : ∀ r, R₀ ≤ r → Mt51a.maxModulus f r ≤ C * Mt51a.maxTerm f r) :
    ∃ (R : ℕ → ℝ) (N : ℕ → ℕ),
      (∀ j, R₀ ≤ R j ∧ 0 < R j) ∧ StrictMono R ∧ StrictMono N ∧
      Tendsto R atTop atTop ∧
      (∀ j k, Mt51a.IsMax f (R j) k ↔ k = N j ∨ k = N (j + 1)) ∧
      (∀ j ρ, ρ ∈ Icc (R j) (R (j + 1)) → Mt51a.IsMax f ρ (N (j + 1))) ∧
      (∀ j ρ, ρ ∈ Ioo (R j) (R (j + 1)) →
        ∀ k, Mt51a.IsMax f ρ k → k = N (j + 1)) := by
  apply exists_consecutive_exposed_sequence hf R₀
  intro r hr
  exact noTripleMaxAt_of_cap hf (hR₀.trans_le hr) hC (hcap r hr)

/-- The exposed-index differences are positive natural-number gaps. -/
theorem exposed_index_gap_pos {N : ℕ → ℕ} (hN : StrictMono N) (j : ℕ) :
    0 < N (j + 1) - N j :=
  Nat.sub_pos_of_lt (hN (Nat.lt_succ_self j))

/-- Positive successive radii give positive logarithmic plateau lengths. -/
theorem log_plateau_length_pos {R : ℕ → ℝ} (hRpos : ∀ j, 0 < R j)
    (hR : StrictMono R) (j : ℕ) :
    0 < Real.log (R (j + 1)) - Real.log (R j) :=
  sub_pos.mpr (Real.log_lt_log (hRpos j) (hR (Nat.lt_succ_self j)))

/-- Cofinality of the radii proves divergence of the sum of logarithmic
plateau lengths, by an exact telescoping identity. -/
theorem nonsummable_log_plateau_lengths {R : ℕ → ℝ}
    (hRpos : ∀ j, 0 < R j) (hR : StrictMono R) (hcofinal : Tendsto R atTop atTop) :
    ¬ Summable (fun j => Real.log (R (j + 1)) - Real.log (R j)) := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun j => (log_plateau_length_pos hRpos hR j).le)).2
  have htele (n : ℕ) :
      (∑ j ∈ Finset.range n, (Real.log (R (j + 1)) - Real.log (R j))) =
        Real.log (R n) - Real.log (R 0) :=
    Finset.sum_range_sub (fun j => Real.log (R j)) n
  simp only [htele]
  have hlog : Tendsto (fun j => Real.log (R j)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcofinal
  simpa only [sub_eq_add_neg] using
    tendsto_atTop_add_const_right atTop (-Real.log (R 0)) hlog

end Erdos513.Analytic
