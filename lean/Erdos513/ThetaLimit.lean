/-
The actual limit-inferior value for every member of the He--Tang family.
Section2 of Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
The global optimality among arbitrary entire functions is a separate problem.
-/
import Erdos513.ThetaBilateral
import Erdos513.AnnulusComparison
import Mathlib.Tactic

namespace Erdos513.Theta

open Filter
open scoped Topology

theorem knotRadius_strictMono (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    StrictMono (knotRadius q) := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold knotRadius
  apply (inv_lt_inv₀ (pow_pos hq _) (pow_pos hq _)).mpr
  rw [pow_succ]
  nlinarith [pow_pos hq (k + 1)]

theorem exists_knot_interval (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (K : ℕ) {r : ℝ} (hr : knotRadius q K ≤ r) :
    ∃ k : ℕ, K ≤ k ∧ knotRadius q k ≤ r ∧ r ≤ knotRadius q (k + 1) := by
  have hex : ∃ m : ℕ, r < knotRadius q m := by
    exact ((tendsto_knotRadius_atTop q hq hq1).eventually (eventually_gt_atTop r)).exists
  let m := Nat.find hex
  have hm : r < knotRadius q m := Nat.find_spec hex
  have hKm : K < m := by
    by_contra h
    have hmk : m ≤ K := Nat.le_of_not_gt h
    have hmono := (knotRadius_strictMono q hq hq1).monotone hmk
    linarith
  refine ⟨m - 1, by omega, ?_, ?_⟩
  · apply le_of_not_gt
    exact Nat.find_min hex (by omega : m - 1 < m)
  · have heq : m - 1 + 1 = m := by omega
    rw [heq]
    exact hm.le

/-- A strict bound above the bilateral norm bounds M/μ at every sufficiently
large radius, including radii between the knots. -/
theorem eventually_maxModulus_le (q t : ℝ) (hq : 0 < q) (hq1 : q < 1)
    {C : ℝ} (hC : bilateralNorm q t < C) :
    ∀ᶠ r : ℝ in atTop,
      Mt51a.maxModulus (entire q t) r ≤ C * Mt51a.maxTerm (entire q t) r := by
  have hC0 : 0 ≤ C := ((bilateralNorm_pos q t hq hq1).trans hC).le
  have hev := (tendsto_maxModulus_div_maxTerm_knots q t hq hq1).eventually
    (eventually_lt_nhds hC)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  filter_upwards [eventually_ge_atTop (knotRadius q K)] with r hr
  obtain ⟨k, hk, hleft, hright⟩ := exists_knot_interval q hq hq1 K hr
  have hbound : ∀ j, K ≤ j → Mt51a.maxModulus (entire q t) (knotRadius q j) ≤
      C * Mt51a.maxTerm (entire q t) (knotRadius q j) := by
    intro j hj
    exact ((div_lt_iff₀ (Analytic.maxTerm_pos
      (isTranscendentalEntire_entire q t hq hq1) (knotRadius_pos hq j))).mp (hK j hj)).le
  exact Analytic.maxModulus_le_between_active (differentiable_entire q t hq hq1)
    (knotRadius_pos hq k) ((knotRadius_strictMono q hq hq1).monotone (Nat.le_succ k))
    hC0 (k + 1) (isMax_knot_succ q t hq hq1 k) (isMax_knot q t hq hq1 (k + 1))
    (hbound k hk) (hbound (k + 1) (by omega)) ⟨hleft, hright⟩

theorem inv_bilateralNorm_le_lowerRatio (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    (bilateralNorm q t)⁻¹ ≤ Analytic.lowerRatio (entire q t) := by
  have hf := isTranscendentalEntire_entire q t hq hq1
  have hA := bilateralNorm_pos q t hq hq1
  apply (le_liminf_iff' (Analytic.ratio_bounded_above hf).isCoboundedUnder_ge
    (Analytic.ratio_bounded_below hf)).mpr
  intro x hx
  by_cases hx0 : 0 < x
  · have hAx : bilateralNorm q t < x⁻¹ := by
      rw [← one_div]
      apply (lt_div_iff₀ hx0).mpr
      have hp := (lt_div_iff₀ hA).mp (show x < 1 / bilateralNorm q t by simpa using hx)
      nlinarith
    obtain ⟨C, hAC, hCx⟩ := exists_between hAx
    have hC0 : 0 < C := hA.trans hAC
    have hxC : x ≤ C⁻¹ := by
      apply le_of_lt
      rw [← one_div]
      apply (lt_div_iff₀ hC0).mpr
      have hp := (lt_div_iff₀ hx0).mp (show C < 1 / x by simpa using hCx)
      nlinarith
    filter_upwards [eventually_maxModulus_le q t hq hq1 hAC,
      eventually_gt_atTop (0 : ℝ)] with r hr hr0
    apply hxC.trans
    unfold Analytic.ratio
    have hM := Mt51a.maxModulus_pos hf hr0
    apply (le_div_iff₀ hM).mpr
    have h : Mt51a.maxModulus (entire q t) r / C ≤ Mt51a.maxTerm (entire q t) r :=
      (div_le_iff₀ hC0).mpr (by simpa [mul_comm] using hr)
    simpa [div_eq_mul_inv, mul_comm] using h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (le_of_not_gt hx0).trans (Analytic.ratio_nonneg hf hr)

theorem lowerRatio_le_inv_bilateralNorm (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Analytic.lowerRatio (entire q t) ≤ (bilateralNorm q t)⁻¹ := by
  have hf := isTranscendentalEntire_entire q t hq hq1
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  have hev := (tendsto_ratio_knots q t hq hq1).eventually (eventually_lt_nhds hb)
  have hfreq : ∃ᶠ r : ℝ in atTop, Analytic.ratio (entire q t) r ≤ b :=
    (tendsto_knotRadius_atTop q hq hq1).frequently (hev.mono (fun _ h => h.le)).frequently
  exact liminf_le_of_frequently_le hfreq (Analytic.ratio_bounded_below hf)

/-- The exact (bounded-ratio) limit inferior for every He--Tang entire function. -/
theorem lowerRatio_entire (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Analytic.lowerRatio (entire q t) = (bilateralNorm q t)⁻¹ :=
  le_antisymm (lowerRatio_le_inv_bilateralNorm q t hq hq1)
    (inv_bilateralNorm_le_lowerRatio q t hq hq1)

theorem inv_bilateralNorm_le_B (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    (bilateralNorm q t)⁻¹ ≤ Mt51a.B := by
  rw [← lowerRatio_entire q t hq hq1]
  exact Analytic.lowerRatio_le_B (isTranscendentalEntire_entire q t hq hq1)

end Erdos513.Theta
