/-
Analytic properties of the actual He--Tang attaining-family candidate.

The coefficients and function are those defined in Theta.lean. This file proves
their convergence, entire differentiability, Taylor-coefficient identification,
and transcendence using Mathlib's scalar formal-power-series infrastructure.
-/
import Erdos513.Theta
import Erdos513.AnalyticBasic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Algebra.Order.SuccPred

namespace Erdos513.Theta

open Filter
open scoped Topology

/-- The actual scalar formal power series of the candidate. -/
noncomputable def formalSeries (q t : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (coefficient q t)

theorem coefficient_norm_ratio (q t : ℝ) (hq : 0 < q) (n : ℕ) :
    ‖coefficient q t (n + 1)‖ / ‖coefficient q t n‖ = q ^ (n + 1) := by
  rw [coefficient_succ, norm_mul, norm_mul, norm_pow, norm_pow, norm_arc,
    one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  exact mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr (coefficient_ne_zero q t hq n))

theorem tendsto_coefficient_norm_ratio (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => ‖coefficient q t (n + 1)‖ / ‖coefficient q t n‖)
      atTop (𝓝 0) := by
  simp_rw [coefficient_norm_ratio q t hq, pow_succ]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).mul_const q

/-- Gaussian coefficient decay makes the power-series convergence radius infinite. -/
theorem formalSeries_radius (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    (formalSeries q t).radius = ⊤ := by
  apply FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto
  · exact Eventually.of_forall (coefficient_ne_zero q t hq)
  · exact tendsto_coefficient_norm_ratio q t hq hq1

theorem formalSeries_sum_eq (q t : ℝ) : (formalSeries q t).sum = entire q t := by
  funext z
  change FormalMultilinearSeries.ofScalarsSum (coefficient q t) z = entire q t z
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  simp only [entire, smul_eq_mul]

/-- The defining series has its stated sum at every complex argument. -/
theorem hasSum_entire (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (z : ℂ) :
    HasSum (fun n : ℕ => coefficient q t n * z ^ n) (entire q t z) := by
  have h := (formalSeries q t).hasSum (x := z) (by
    rw [formalSeries_radius q t hq hq1]
    simp)
  rw [formalSeries_sum_eq] at h
  simpa only [formalSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using h

theorem summable_entire (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (fun n : ℕ => coefficient q t n * z ^ n) :=
  (hasSum_entire q t hq hq1 z).summable

/-- The family has the declared power series on the whole complex plane. -/
theorem hasFPowerSeriesOnBall_entire (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    HasFPowerSeriesOnBall (entire q t) (formalSeries q t) 0 ⊤ := by
  have h := (formalSeries q t).hasFPowerSeriesOnBall (by
    rw [formalSeries_radius q t hq hq1]
    exact ENNReal.zero_lt_top)
  rwa [formalSeries_radius q t hq hq1, formalSeries_sum_eq] at h

theorem analyticAt_entire (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (z : ℂ) :
    AnalyticAt ℂ (entire q t) z :=
  (hasFPowerSeriesOnBall_entire q t hq hq1).analyticAt_of_mem (by simp)

theorem differentiable_entire (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Differentiable ℂ (entire q t) :=
  fun z => (analyticAt_entire q t hq hq1 z).differentiableAt

/-- The candidate's actual analytic Taylor coefficients are its defining coefficients. -/
theorem coeff_entire (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    Mt51a.coeff (entire q t) n = coefficient q t n := by
  have h := (hasFPowerSeriesOnBall_entire q t hq hq1).factorial_smul (1 : ℂ) n
  simp only [formalSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    one_pow, mul_one, nsmul_eq_mul] at h
  unfold Mt51a.coeff
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  exact mul_div_cancel_left₀ _ hn

/-- All coefficients are nonzero, so the entire function cannot be a polynomial. -/
theorem isTranscendentalEntire_entire (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Mt51a.IsTranscendentalEntire (entire q t) := by
  refine ⟨differentiable_entire q t hq hq1, ?_⟩
  intro p
  by_contra h
  push Not at h
  have heq : entire q t = fun z => p.eval z := funext h
  have hz : Mt51a.coeff (entire q t) (p.natDegree + 1) = 0 := by
    rw [heq, Mt51a.coeff, Erdos513.Analytic.iteratedDeriv_polynomial,
      Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)]
    simp
  rw [coeff_entire q t hq hq1] at hz
  exact coefficient_ne_zero q t hq _ hz

/-- Knot number `k` is the radius `q^(-(k+1))`, where terms `k` and `k+1` tie. -/
noncomputable def knotRadius (q : ℝ) (k : ℕ) : ℝ := (q ^ (k + 1))⁻¹

theorem knotRadius_pos {q : ℝ} (hq : 0 < q) (k : ℕ) : 0 < knotRadius q k :=
  inv_pos.mpr (pow_pos hq _)

/-- These explicitly computed knots escape to infinity. -/
theorem tendsto_knotRadius_atTop (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (knotRadius q) atTop atTop := by
  change Tendsto (fun k : ℕ => (q ^ (k + 1))⁻¹) atTop atTop
  have h := (tendsto_add_atTop_iff_nat 1).2
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hq).2 hq1))
  simpa only [inv_pow] using h

theorem term_entire (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (r : ℝ) (n : ℕ) :
    Mt51a.term (entire q t) r n = q ^ triangular n * r ^ n := by
  rw [Mt51a.term, coeff_entire q t hq hq1, norm_coefficient q t hq.le]

theorem term_entire_succ (q t : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (r : ℝ) (n : ℕ) :
    Mt51a.term (entire q t) r (n + 1) =
      Mt51a.term (entire q t) r n * (q ^ (n + 1) * r) := by
  rw [term_entire q t hq hq1, term_entire q t hq hq1, triangular_succ,
    pow_add, pow_succ]
  ring

theorem knot_factor_ge_one (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    {n k : ℕ} (hn : n ≤ k) : 1 ≤ q ^ (n + 1) * knotRadius q k := by
  change 1 ≤ q ^ (n + 1) * (q ^ (k + 1))⁻¹
  rw [← div_eq_mul_inv, one_le_div (pow_pos hq _)]
  exact pow_le_pow_of_le_one hq.le hq1.le (Nat.succ_le_succ hn)

theorem knot_factor_le_one (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    {n k : ℕ} (hn : k ≤ n) : q ^ (n + 1) * knotRadius q k ≤ 1 := by
  change q ^ (n + 1) * (q ^ (k + 1))⁻¹ ≤ 1
  rw [← div_eq_mul_inv, div_le_one (pow_pos hq _)]
  exact pow_le_pow_of_le_one hq.le hq1.le (Nat.succ_le_succ hn)

/-- The coefficient of index `k` is an actual maximum term at the `k`-th knot. -/
theorem isMax_knot (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    Mt51a.IsMax (entire q t) (knotRadius q k) k := by
  have hr := knotRadius_pos hq k
  refine ⟨?_, ?_⟩
  · rw [coeff_entire q t hq hq1]
    exact coefficient_ne_zero q t hq k
  · have hup : MonotoneOn (Mt51a.term (entire q t) (knotRadius q k)) (Set.Iic k) := by
      apply monotoneOn_of_le_add_one Set.ordConnected_Iic
      intro n _ hn _
      rw [term_entire_succ q t hq hq1]
      have hfac := knot_factor_ge_one q hq hq1 hn
      have hnonneg := Mt51a.term_nonneg (f := entire q t) (knotRadius q k) hr.le n
      nlinarith
    have hdown : AntitoneOn (Mt51a.term (entire q t) (knotRadius q k)) (Set.Ici k) := by
      apply antitoneOn_nat_Ici_of_succ_le
      intro n hn
      rw [term_entire_succ q t hq hq1]
      have hfac := knot_factor_le_one q hq hq1 hn
      have hnonneg := Mt51a.term_nonneg (f := entire q t) (knotRadius q k) hr.le n
      nlinarith
    intro n
    rcases le_total n k with hn | hn
    · exact hup hn (by simp) hn
    · exact hdown (by simp) hn hn

theorem term_knot_tie (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    Mt51a.term (entire q t) (knotRadius q k) (k + 1) =
      Mt51a.term (entire q t) (knotRadius q k) k := by
  rw [term_entire_succ q t hq hq1, knotRadius, mul_inv_cancel₀ (pow_ne_zero _ hq.ne'),
    mul_one]

/-- The following coefficient ties the maximum at the same radius. -/
theorem isMax_knot_succ (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    Mt51a.IsMax (entire q t) (knotRadius q k) (k + 1) := by
  refine ⟨?_, ?_⟩
  · rw [coeff_entire q t hq hq1]
    exact coefficient_ne_zero q t hq _
  · intro n
    rw [term_knot_tie q t hq hq1]
    exact (isMax_knot q t hq hq1 k).2 n

theorem two_mul_triangular (n : ℕ) : 2 * triangular n = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [triangular_succ]; nlinarith

theorem term_knot_value (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    Mt51a.term (entire q t) (knotRadius q k) k = (q ^ triangular k)⁻¹ := by
  rw [term_entire q t hq hq1, knotRadius, inv_pow, ← pow_mul]
  have hk : (k + 1) * k = triangular k + triangular k := by
    nlinarith [two_mul_triangular k]
  rw [hk, pow_add]
  field_simp

/-- Exact maximum term at every knot, without an asymptotic approximation. -/
theorem maxTerm_knot (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    Mt51a.maxTerm (entire q t) (knotRadius q k) = (q ^ triangular k)⁻¹ := by
  rw [Mt51a.maxTerm_eq_of_isMax (isMax_knot q t hq hq1 k),
    term_knot_value q t hq hq1]

end Erdos513.Theta
