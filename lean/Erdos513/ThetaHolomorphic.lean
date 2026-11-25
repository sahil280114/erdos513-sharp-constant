/-
Holomorphy and termwise curvature differentiation of the actual theta series.
The real phase and angular parameter derivatives used in Section 4 require
their own chain-rule and polynomial-derivative bounds beyond this file.
-/
import Erdos513.ThetaContinuity
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv

namespace Erdos513.Theta

open Filter
open scoped Topology

/-- The same theta sum with its complex curvature exposed as one variable. -/
noncomputable def curvatureSeries (w : ℂ) (y : ℝ) : ℂ :=
  ∑' n : ℕ, w ^ triangular n * (oddCosine n y : ℂ)

theorem curvatureSeries_eq_innerSeries (q t y : ℝ) :
    curvatureSeries ((q : ℂ) * arc t) y = innerSeries q t y := rfl

theorem curvatureTerm_norm_le {Q : ℝ} {w : ℂ} (hQ : 0 ≤ Q) (hw : ‖w‖ ≤ Q)
    (y : ℝ) (n : ℕ) :
    ‖w ^ triangular n * (oddCosine n y : ℂ)‖ ≤
      Q ^ triangular n * (4 * |y| + 3) ^ n := by
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hw _)
    (oddCosine_abs_le_bound (abs_nonneg y) le_rfl n) (abs_nonneg _) (pow_nonneg hQ _)

/-- Local uniform convergence of polynomial summands proves complex
differentiability in the curvature variable on each disk of radius below one. -/
theorem differentiableOn_curvatureSeries (Q : ℝ) (hQ : 0 < Q) (hQ1 : Q < 1) (y : ℝ) :
    DifferentiableOn ℂ (fun w => curvatureSeries w y) (Metric.ball (0 : ℂ) Q) := by
  apply Complex.differentiableOn_tsum_of_summable_norm
    (summable_gaussian_weight Q (4 * |y| + 3) hQ hQ1 (by positivity))
  · intro n
    exact ((differentiable_id.pow _).mul_const _).differentiableOn
  · exact Metric.isOpen_ball
  · intro n w hw
    apply curvatureTerm_norm_le hQ.le
    exact (by simpa [Metric.mem_ball] using hw : ‖w‖ < Q).le

theorem analyticAt_curvatureSeries {w : ℂ} (hw : ‖w‖ < 1) (y : ℝ) :
    AnalyticAt ℂ (fun w => curvatureSeries w y) w := by
  obtain ⟨Q, hwQ, hQ1⟩ := exists_between hw
  have hQ : 0 < Q := (norm_nonneg w).trans_lt hwQ
  apply (differentiableOn_curvatureSeries Q hQ hQ1 y).analyticAt
  exact Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hwQ)

/-- The curvature derivative is the genuine sum of the differentiated
polynomial terms; no unproved interchange of limits is used. -/
theorem hasSum_deriv_curvatureSeries {w : ℂ} (hw : ‖w‖ < 1) (y : ℝ) :
    HasSum (fun n : ℕ => (triangular n : ℂ) * w ^ (triangular n - 1) *
      (oddCosine n y : ℂ)) (deriv (fun w => curvatureSeries w y) w) := by
  obtain ⟨Q, hwQ, hQ1⟩ := exists_between hw
  have hQ : 0 < Q := (norm_nonneg w).trans_lt hwQ
  have hf : ∀ n : ℕ, DifferentiableOn ℂ
      (fun w : ℂ => w ^ triangular n * (oddCosine n y : ℂ)) (Metric.ball (0 : ℂ) Q) := by
    intro n
    exact ((differentiable_id.pow _).mul_const _).differentiableOn
  have hbound : ∀ (n : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) Q →
      ‖z ^ triangular n * (oddCosine n y : ℂ)‖ ≤
        Q ^ triangular n * (4 * |y| + 3) ^ n := by
    intro n z hz
    exact curvatureTerm_norm_le hQ.le
      (by simpa [Metric.mem_ball] using hz : ‖z‖ < Q).le y n
  have h := Complex.hasSum_deriv_of_summable_norm
    (summable_gaussian_weight Q (4 * |y| + 3) hQ hQ1 (by positivity))
    hf Metric.isOpen_ball hbound (z := w) (by simpa [Metric.mem_ball] using hwQ)
  convert h using 1
  · ext n
    exact ((hasDerivAt_pow (triangular n) w).mul_const (oddCosine n y : ℂ)).deriv.symm
  · rfl

/-- Radial parameter differentiability follows from curvature holomorphy and
the real-to-complex chain rule. -/
theorem differentiableAt_innerSeries_q (q t y : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    DifferentiableAt ℝ (fun Q => innerSeries Q t y) q := by
  have hw : ‖(q : ℂ) * arc t‖ < 1 := by
    simpa [Complex.norm_real, abs_of_pos hq] using hq1
  have hd := (analyticAt_curvatureSeries hw y).differentiableAt
  have hcomp := hd.comp (q : ℂ)
    ((differentiable_id.mul_const (arc t)).differentiableAt :
      DifferentiableAt ℂ (fun z : ℂ => z * arc t) (q : ℂ))
  exact hcomp.hasDerivAt.comp_ofReal.differentiableAt

theorem hasDerivAt_innerSeries_q (q t y : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun Q => innerSeries Q t y)
      (deriv (fun w => curvatureSeries w y) ((q : ℂ) * arc t) * arc t) q := by
  have hw : ‖(q : ℂ) * arc t‖ < 1 := by
    simpa [Complex.norm_real, abs_of_pos hq] using hq1
  have h := (analyticAt_curvatureSeries hw y).differentiableAt.hasDerivAt.comp (q : ℂ)
    ((hasDerivAt_id (q : ℂ)).mul_const (arc t))
  simpa only [one_mul, Function.comp_apply, id_eq, curvatureSeries_eq_innerSeries]
    using! h.comp_ofReal

/-- The actual radial derivative is obtained by termwise differentiation. -/
theorem hasSum_deriv_innerSeries_q (q t y : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => (triangular n : ℂ) * ((q : ℂ) * arc t) ^ (triangular n - 1) *
      (oddCosine n y : ℂ) * arc t) (deriv (fun Q => innerSeries Q t y) q) := by
  have hw : ‖(q : ℂ) * arc t‖ < 1 := by
    simpa [Complex.norm_real, abs_of_pos hq] using hq1
  rw [(hasDerivAt_innerSeries_q q t y hq hq1).deriv]
  exact (hasSum_deriv_curvatureSeries hw y).mul_right _

@[fun_prop] theorem differentiable_arc : Differentiable ℝ arc := by
  have hd : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := by intro t; positivity
  have hre : Differentiable ℝ (fun t : ℝ => (t ^ 2 - 1) / (1 + t ^ 2)) :=
    ((differentiable_id.pow 2).sub (differentiable_const 1)).div
      ((differentiable_const 1).add (differentiable_id.pow 2)) hd
  have him : Differentiable ℝ (fun t : ℝ => 2 * t / (1 + t ^ 2)) :=
    ((differentiable_const 2).mul differentiable_id).div
      ((differentiable_const 1).add (differentiable_id.pow 2)) hd
  have h := (Complex.differentiable_ofReal.comp hre).add
    ((Complex.differentiable_ofReal.comp him).mul_const Complex.I)
  convert h using 1
  ext t
  exact (Complex.re_add_im (arc t)).symm

theorem differentiableAt_innerSeries_t (q t y : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    DifferentiableAt ℝ (fun T => innerSeries q T y) t := by
  have hw : ‖(q : ℂ) * arc t‖ < 1 := by
    simpa [Complex.norm_real, abs_of_pos hq] using hq1
  have hd := (analyticAt_curvatureSeries hw y).differentiableAt.restrictScalars ℝ
  exact hd.comp t ((differentiable_arc.const_mul (q : ℂ)).differentiableAt)

end Erdos513.Theta
