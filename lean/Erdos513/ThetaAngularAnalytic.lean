/-
Angular-variable analyticity for the infinite theta expression, with genuine
real partial differentiability of all three parameters in the target system.
-/
import Erdos513.ThetaHolomorphic

namespace Erdos513.Theta

open Filter
open scoped Topology

/-- The same odd-angle recurrence evaluated over the complex numbers. -/
def oddCosineComplex : ℕ → ℂ → ℂ
  | 0, _ => 1
  | 1, z => 4 * z - 3
  | n + 2, z => (4 * z - 2) * oddCosineComplex (n + 1) z - oddCosineComplex n z

@[simp] theorem oddCosineComplex_ofReal (n : ℕ) (y : ℝ) :
    oddCosineComplex n (y : ℂ) = (oddCosine n y : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [oddCosineComplex, oddCosine]
  | one => simp [oddCosineComplex, oddCosine]
  | more n h0 h1 => simp [oddCosineComplex, oddCosine, h0, h1]

@[fun_prop] theorem differentiable_oddCosineComplex (n : ℕ) :
    Differentiable ℂ (oddCosineComplex n) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [oddCosineComplex] using (differentiable_const (1 : ℂ))
  | one => simp only [oddCosineComplex]; fun_prop
  | more n h0 h1 =>
      simp only [oddCosineComplex]
      exact (((differentiable_const 4).mul differentiable_id).sub
        (differentiable_const 2)).mul h1 |>.sub h0

theorem norm_oddCosineComplex_le {Y : ℝ} {z : ℂ} (hY : 0 ≤ Y) (hz : ‖z‖ ≤ Y) :
    ∀ n : ℕ, ‖oddCosineComplex n z‖ ≤ (4 * Y + 3) ^ n := by
  apply Nat.twoStepInduction
  · simp [oddCosineComplex]
  · simp only [oddCosineComplex, pow_one]
    calc
      ‖4 * z - 3‖ ≤ ‖4 * z‖ + ‖(3 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 4 * Y + 3 := by simp only [norm_mul, Complex.norm_ofNat]; linarith
  · intro n h0 h1
    have hfac : ‖4 * z - 2‖ ≤ 4 * Y + 2 := by
      calc
        ‖4 * z - 2‖ ≤ ‖4 * z‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 4 * Y + 2 := by simp only [norm_mul, Complex.norm_ofNat]; linarith
    have hn : 0 ≤ (4 * Y + 3) ^ n := pow_nonneg (by linarith) _
    have hpow : (4 * Y + 3) ^ n ≤ (4 * Y + 3) ^ (n + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right hn (by linarith)
    calc
      ‖oddCosineComplex (n + 2) z‖ ≤ ‖4 * z - 2‖ * ‖oddCosineComplex (n + 1) z‖ +
          ‖oddCosineComplex n z‖ := by
        simpa only [oddCosineComplex, norm_mul] using
          norm_sub_le ((4 * z - 2) * oddCosineComplex (n + 1) z) (oddCosineComplex n z)
      _ ≤ (4 * Y + 2) * (4 * Y + 3) ^ (n + 1) + (4 * Y + 3) ^ n := by gcongr
      _ ≤ (4 * Y + 3) ^ (n + 2) := by
        rw [show n + 2 = (n + 1) + 1 by omega]
        conv_rhs => rw [pow_succ]
        nlinarith

/-- Complexifying the angular polynomial variable preserves the actual series. -/
noncomputable def angularSeries (w z : ℂ) : ℂ :=
  ∑' n : ℕ, w ^ triangular n * oddCosineComplex n z

theorem angularSeries_ofReal (w : ℂ) (y : ℝ) :
    angularSeries w (y : ℂ) = curvatureSeries w y := by
  simp only [angularSeries, curvatureSeries, oddCosineComplex_ofReal]

theorem differentiableOn_angularSeries {w : ℂ} (hw : ‖w‖ < 1)
    (Y : ℝ) (hY : 0 ≤ Y) :
    DifferentiableOn ℂ (angularSeries w) (Metric.ball (0 : ℂ) Y) := by
  obtain ⟨Q, hwQ, hQ1⟩ := exists_between hw
  have hQ : 0 < Q := (norm_nonneg w).trans_lt hwQ
  apply Complex.differentiableOn_tsum_of_summable_norm
    (summable_gaussian_weight Q (4 * Y + 3) hQ hQ1 (by linarith))
  · intro n
    exact ((differentiable_oddCosineComplex n).const_mul _).differentiableOn
  · exact Metric.isOpen_ball
  · intro n z hz
    have hzY : ‖z‖ ≤ Y := (by simpa [Metric.mem_ball] using hz : ‖z‖ < Y).le
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hwQ.le _)
      (norm_oddCosineComplex_le hY hzY n) (norm_nonneg _) (pow_nonneg hQ.le _)

/-- For fixed curvature of modulus below one, the angular series is entire. -/
theorem analyticAt_angularSeries {w : ℂ} (hw : ‖w‖ < 1) (z : ℂ) :
    AnalyticAt ℂ (angularSeries w) z := by
  apply (differentiableOn_angularSeries hw (‖z‖ + 1) (by positivity)).analyticAt
  apply Metric.isOpen_ball.mem_nhds
  simp [Metric.mem_ball]

/-- Termwise angular differentiation is justified by local uniform convergence
of the original holomorphic polynomial series. -/
theorem hasSum_deriv_angularSeries {w : ℂ} (hw : ‖w‖ < 1) (z : ℂ) :
    HasSum (fun n : ℕ => w ^ triangular n * deriv (oddCosineComplex n) z)
      (deriv (angularSeries w) z) := by
  obtain ⟨Q, hwQ, hQ1⟩ := exists_between hw
  have hQ : 0 < Q := (norm_nonneg w).trans_lt hwQ
  let Y := ‖z‖ + 1
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hf : ∀ n : ℕ, DifferentiableOn ℂ
      (fun u : ℂ => w ^ triangular n * oddCosineComplex n u) (Metric.ball (0 : ℂ) Y) := by
    intro n
    exact ((differentiable_oddCosineComplex n).const_mul _).differentiableOn
  have hbound : ∀ (n : ℕ) (u : ℂ), u ∈ Metric.ball (0 : ℂ) Y →
      ‖w ^ triangular n * oddCosineComplex n u‖ ≤
        Q ^ triangular n * (4 * Y + 3) ^ n := by
    intro n u hu
    have huY : ‖u‖ ≤ Y := (by simpa [Metric.mem_ball] using hu : ‖u‖ < Y).le
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hwQ.le _)
      (norm_oddCosineComplex_le hY huY n) (norm_nonneg _) (pow_nonneg hQ.le _)
  have h := Complex.hasSum_deriv_of_summable_norm
    (summable_gaussian_weight Q (4 * Y + 3) hQ hQ1 (by linarith))
    hf Metric.isOpen_ball hbound (z := z) (by simp [Y, Metric.mem_ball])
  convert h using 1
  · ext n
    exact (((differentiable_oddCosineComplex n) z).hasDerivAt.const_mul
      (w ^ triangular n)).deriv.symm
  · rfl

theorem differentiableAt_innerSeries_y (q t y : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    DifferentiableAt ℝ (innerSeries q t) y := by
  have hw : ‖(q : ℂ) * arc t‖ < 1 := by
    simpa [Complex.norm_real, abs_of_pos hq] using hq1
  have h := (analyticAt_angularSeries hw (y : ℂ)).differentiableAt.hasDerivAt.comp_ofReal
  simpa only [angularSeries_ofReal, curvatureSeries_eq_innerSeries] using h.differentiableAt

theorem hasSum_deriv_innerSeries_y (q t y : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => ((q : ℂ) * arc t) ^ triangular n *
      deriv (oddCosineComplex n) (y : ℂ)) (deriv (innerSeries q t) y) := by
  have hw : ‖(q : ℂ) * arc t‖ < 1 := by
    simpa [Complex.norm_real, abs_of_pos hq] using hq1
  have h := (analyticAt_angularSeries hw (y : ℂ)).differentiableAt.hasDerivAt.comp_ofReal
  have h' : HasDerivAt (innerSeries q t)
      (deriv (angularSeries ((q : ℂ) * arc t)) (y : ℂ)) y := by
    simpa only [angularSeries_ofReal, curvatureSeries_eq_innerSeries] using! h
  rw [h'.deriv]
  exact hasSum_deriv_angularSeries hw (y : ℂ)

/-- The differentiated recurrence is the first angular jet used by the source. -/
theorem deriv_oddCosineComplex_succ_succ (n : ℕ) (z : ℂ) :
    deriv (oddCosineComplex (n + 2)) z =
      4 * oddCosineComplex (n + 1) z + (4 * z - 2) * deriv (oddCosineComplex (n + 1)) z -
        deriv (oddCosineComplex n) z := by
  have hf := ((hasDerivAt_id z).const_mul 4).sub_const 2
  have h := (hf.mul ((differentiable_oddCosineComplex (n + 1)) z).hasDerivAt).sub
    ((differentiable_oddCosineComplex n) z).hasDerivAt
  simpa only [oddCosineComplex, id_eq, mul_one, Pi.mul_apply, Pi.sub_apply] using! h.deriv

theorem differentiable_normSq_real : Differentiable ℝ Complex.normSq := by
  have h := (Complex.reCLM.differentiable.mul Complex.reCLM.differentiable).add
    (Complex.imCLM.differentiable.mul Complex.imCLM.differentiable)
  exact h

theorem differentiableAt_squaredValue_q (q t y : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    DifferentiableAt ℝ (fun Q => squaredValue Q t y) q :=
  ((differentiable_normSq_real _).comp q
    (differentiableAt_innerSeries_q q t y hq hq1)).const_mul (4 * y)

theorem differentiableAt_squaredValue_t (q t y : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    DifferentiableAt ℝ (fun T => squaredValue q T y) t :=
  ((differentiable_normSq_real _).comp t
    (differentiableAt_innerSeries_t q t y hq hq1)).const_mul (4 * y)

theorem differentiableAt_squaredValue_y (q t y : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    DifferentiableAt ℝ (squaredValue q t) y :=
  (((differentiable_const 4).mul differentiable_id).differentiableAt).mul
    ((differentiable_normSq_real _).comp y (differentiableAt_innerSeries_y q t y hq hq1))

end Erdos513.Theta
