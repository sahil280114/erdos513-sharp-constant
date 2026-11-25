/-
Actual radial bounds used in the compact reduction of Section 4 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.

The large-radius bound is obtained from four genuine Taylor coefficients at
cofinal maximum-term knots and the previously proved Bessel inequality. The
small-radius bound evaluates the actual infinite profile and uses its proved
Gaussian remainder. No numerical localization certificate is assumed.
New formalization prepared with AI assistance, November 2026. Apache 2.0.
-/
import Erdos513.ThetaMinimization
import Erdos513.CurvatureProfiles
import Erdos513.ExposedTies

namespace Erdos513.Theta

open Filter
open scoped Topology BigOperators

theorem term_before_knot (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    Mt51a.term (entire q t) (knotRadius q (k + 1)) k =
      q * Mt51a.maxTerm (entire q t) (knotRadius q (k + 1)) := by
  rw [Mt51a.maxTerm_eq_of_isMax (isMax_knot q t hq hq1 (k + 1)),
    term_entire_succ q t hq hq1, knotRadius]
  rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ]
  field_simp

theorem term_after_knot (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    Mt51a.term (entire q t) (knotRadius q (k + 1)) (k + 3) =
      q * Mt51a.maxTerm (entire q t) (knotRadius q (k + 1)) := by
  rw [show k + 3 = (k + 2) + 1 by omega, term_entire_succ q t hq hq1]
  rw [show k + 2 = (k + 1) + 1 by omega, term_knot_tie q t hq hq1,
    Mt51a.maxTerm_eq_of_isMax (isMax_knot q t hq hq1 (k + 1)), knotRadius]
  rw [pow_succ]
  field_simp
  simp only [pow_succ]
  ring

/-- Four neighboring Taylor terms contribute the exact factor `2+2q²` at
every knot after the first. -/
theorem four_terms_knot_bound (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    (2 + 2 * q ^ 2) *
      Mt51a.maxTerm (entire q t) (knotRadius q (k + 1)) ^ 2 ≤
        Mt51a.maxModulus (entire q t) (knotRadius q (k + 1)) ^ 2 := by
  have h := Erdos513.Analytic.sum_sq_term_le_maxModulus_sq
    (differentiable_entire q t hq hq1) (knotRadius_pos hq (k + 1))
    ({k, k + 1, k + 2, k + 3} : Finset ℕ)
  have h1 : Mt51a.term (entire q t) (knotRadius q (k + 1)) (k + 1) =
      Mt51a.maxTerm (entire q t) (knotRadius q (k + 1)) :=
    (Mt51a.maxTerm_eq_of_isMax (isMax_knot q t hq hq1 (k + 1))).symm
  have h2 : Mt51a.term (entire q t) (knotRadius q (k + 1)) (k + 2) =
      Mt51a.maxTerm (entire q t) (knotRadius q (k + 1)) := by
    simpa only [show k + 2 = (k + 1) + 1 by omega] using
      (Mt51a.maxTerm_eq_of_isMax (isMax_knot_succ q t hq hq1 (k + 1))).symm
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    show k ≠ k + 1 by omega, show k ≠ k + 2 by omega, show k ≠ k + 3 by omega,
    show k + 1 ≠ k + 2 by omega, show k + 1 ≠ k + 3 by omega,
    show k + 2 ≠ k + 3 by omega, false_or, not_false_eq_true,
    Finset.sum_singleton] at h
  rw [term_before_knot q t hq hq1, term_after_knot q t hq hq1, h1, h2] at h
  nlinarith

theorem four_terms_normalized_knot_bound (q t : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (k : ℕ) :
    2 + 2 * q ^ 2 ≤
      (Mt51a.maxModulus (entire q t) (knotRadius q (k + 1)) /
        Mt51a.maxTerm (entire q t) (knotRadius q (k + 1))) ^ 2 := by
  rw [div_pow]
  apply (le_div_iff₀ (sq_pos_of_pos ?_)).2 (four_terms_knot_bound q t hq hq1 k)
  rw [maxTerm_knot q t hq hq1]
  positivity

/-- The actual infinite bilateral norm satisfies the Section 4 Parseval lower
bound. Its proof passes an unconditional entire-function Bessel bound to the
already established cofinal knot limit. -/
theorem two_add_two_mul_sq_le_bilateralNorm_sq (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    2 + 2 * q ^ 2 ≤ bilateralNorm q t ^ 2 := by
  have ht := (tendsto_add_atTop_iff_nat 1).2
    ((tendsto_maxModulus_div_maxTerm_knots q t hq hq1).pow 2)
  exact ge_of_tendsto' ht (four_terms_normalized_knot_bound q t hq hq1)

theorem norm_constant_profile_zero (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ‖CurvatureProfiles.profile (fun _ => (q : ℂ) * arc t) 0 0‖ = activeNorm q t := by
  rw [← norm_bilateral_arc_eq_activeNorm q t hq hq1]
  have h := bilateral_pair_innerSeries q t hq hq1 0
  simpa [CurvatureProfiles.profile_const_theta] using congrArg norm h.symm

/-- Evaluation at zero gives a genuine lower bound on the full family norm;
the entire remainder after the leading pair is controlled geometrically. -/
theorem small_radius_bilateralNorm_lower (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    2 * (1 - q / (1 - q ^ 2)) ≤ bilateralNorm q t := by
  have hw : CurvatureProfiles.boundedBy (fun _ => (q : ℂ) * arc t) q := by
    intro j
    simp [norm_mul, abs_of_pos hq]
  have htail := CurvatureProfiles.norm_profile_sub_truncated_le
    hq.le hq1 hw 0 1 0
  have htrunc : CurvatureProfiles.truncatedProfile (fun _ => (q : ℂ) * arc t) 0 1 0 = 2 := by
    norm_num [CurvatureProfiles.truncatedProfile, CurvatureProfiles.profileTerm,
      CurvatureProfiles.phase]
  rw [htrunc] at htail
  have hlead := norm_sub_norm_le (2 : ℂ)
    (CurvatureProfiles.profile (fun _ => (q : ℂ) * arc t) 0 0)
  rw [norm_sub_rev] at hlead
  rw [norm_constant_profile_zero q t hq hq1, Complex.norm_ofNat] at hlead
  have hactive := activeNorm_le_bilateralNorm q t hq hq1
  norm_num [CurvatureProfiles.tailBound, triangular, Nat.choose] at htail
  rw [mul_div_assoc] at htail
  linarith

theorem small_radius_uniform_lower (q t : ℝ) (hq : 0 < q) (hqsmall : q ≤ 1 / 8) :
    (110 / 63 : ℝ) ≤ bilateralNorm q t := by
  have hq1 : q < 1 := by linarith
  have h := small_radius_bilateralNorm_lower q t hq hq1
  have hd : 0 < 1 - q ^ 2 := by nlinarith
  have hquot : q / (1 - q ^ 2) ≤ 8 / 63 := by
    apply (div_le_iff₀ hd).2
    nlinarith
  linarith

theorem large_radius_uniform_lower (q t : ℝ) (hqlarge : 7 / 10 ≤ q) (hq1 : q < 1) :
    (149 / 50 : ℝ) ≤ bilateralNorm q t ^ 2 := by
  have hq : 0 < q := by linarith
  have h := two_add_two_mul_sq_le_bilateralNorm_sq q t hq hq1
  nlinarith

end Erdos513.Theta
