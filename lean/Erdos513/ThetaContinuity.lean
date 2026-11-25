/-
Joint continuity of the actual infinite theta series on parameter domains.
This supplies analytic prerequisites for Section 4; it does not assert the
existence, location, uniqueness or critical equations of its global minimizer.
-/
import Erdos513.ThetaAnalytic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Erdos513.Theta

open Filter
open scoped Topology

@[fun_prop] theorem continuous_arc : Continuous arc := by
  have hd : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := by intro t; positivity
  have hre : Continuous (fun t : ℝ => (t ^ 2 - 1) / (1 + t ^ 2)) :=
    ((continuous_id.pow 2).sub continuous_const).div
      (continuous_const.add (continuous_id.pow 2)) hd
  have him : Continuous (fun t : ℝ => 2 * t / (1 + t ^ 2)) :=
    (continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_id.pow 2)) hd
  have h := (Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him).mul
      (continuous_const : Continuous (fun _ : ℝ => Complex.I)))
  convert h using 1
  ext t
  exact (Complex.re_add_im (arc t)).symm

@[fun_prop] theorem continuous_oddCosine (n : ℕ) : Continuous (oddCosine n) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [oddCosine] using (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))
  | one => simp only [oddCosine]; fun_prop
  | more n h0 h1 =>
      simp only [oddCosine]
      exact ((continuous_const.mul continuous_id).sub continuous_const).mul h1 |>.sub h0

/-- A polynomial majorant valid on arbitrary bounded real angular parameters. -/
theorem oddCosine_abs_le_bound {Y y : ℝ} (hY : 0 ≤ Y) (hy : |y| ≤ Y) :
    ∀ n : ℕ, |oddCosine n y| ≤ (4 * Y + 3) ^ n := by
  apply Nat.twoStepInduction
  · simp [oddCosine]
  · simp only [oddCosine, pow_one]
    calc
      |4 * y - 3| ≤ |4 * y| + |(3 : ℝ)| := abs_sub _ _
      _ ≤ 4 * Y + 3 := by rw [abs_mul]; norm_num; linarith
  · intro n h0 h1
    have hfac : |4 * y - 2| ≤ 4 * Y + 2 := by
      calc
        |4 * y - 2| ≤ |4 * y| + |(2 : ℝ)| := abs_sub _ _
        _ ≤ 4 * Y + 2 := by rw [abs_mul]; norm_num; linarith
    have hn : 0 ≤ (4 * Y + 3) ^ n := pow_nonneg (by linarith) _
    have hpow : (4 * Y + 3) ^ n ≤ (4 * Y + 3) ^ (n + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right hn (by linarith)
    calc
      |oddCosine (n + 2) y| ≤ |4 * y - 2| * |oddCosine (n + 1) y| +
          |oddCosine n y| := by
        simpa only [oddCosine, abs_mul] using
          abs_sub ((4 * y - 2) * oddCosine (n + 1) y) (oddCosine n y)
      _ ≤ (4 * Y + 2) * (4 * Y + 3) ^ (n + 1) + (4 * Y + 3) ^ n := by
        gcongr
      _ ≤ (4 * Y + 3) ^ (n + 2) := by
        rw [show n + 2 = (n + 1) + 1 by omega]
        conv_rhs => rw [pow_succ]
        nlinarith

/-- Gaussian coefficient decay dominates every fixed exponential weight. -/
theorem summable_gaussian_weight (Q L : ℝ) (hQ : 0 < Q) (hQ1 : Q < 1) (hL : 0 ≤ L) :
    Summable (fun n : ℕ => Q ^ triangular n * L ^ n) := by
  have h := (summable_entire Q 0 hQ hQ1 (L : ℂ)).norm
  simpa only [norm_mul, norm_coefficient Q 0 hQ.le, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL] using h

theorem thetaTerm_norm_le {Q q t Y y : ℝ} (hq : 0 ≤ q) (hqQ : q ≤ Q)
    (hY : 0 ≤ Y) (hy : |y| ≤ Y) (n : ℕ) :
    ‖((q : ℂ) * arc t) ^ triangular n * (oddCosine n y : ℂ)‖ ≤
      Q ^ triangular n * (4 * Y + 3) ^ n := by
  simp only [norm_mul, norm_pow, norm_arc, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hq]
  exact mul_le_mul (pow_le_pow_left₀ hq hqQ _) (oddCosine_abs_le_bound hY hy n)
    (abs_nonneg _) (pow_nonneg (hq.trans hqQ) _)

/-- A compact radial bound and a bounded angular parameter give a single
summable majorant for all terms, uniformly in the phase parameter. -/
theorem continuousOn_innerSeries_box (Q Y : ℝ) (hQ : 0 < Q) (hQ1 : Q < 1)
    (hY : 0 ≤ Y) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => innerSeries p.1 p.2.1 p.2.2)
      {p | p.1 ∈ Set.Icc (0 : ℝ) Q ∧ |p.2.2| ≤ Y} := by
  apply continuousOn_tsum
  · intro n
    apply Continuous.continuousOn
    fun_prop
  · exact summable_gaussian_weight Q (4 * Y + 3) hQ hQ1 (by linarith)
  · intro n p hp
    exact thetaTerm_norm_le hp.1.1 hp.1.2 hY hp.2 n

/-- The original infinite series is jointly continuous at every admissible
radial parameter, without restricting the real angular parameter `y`. -/
theorem continuousAt_innerSeries (q t y : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => innerSeries p.1 p.2.1 p.2.2) (q, t, y) := by
  let Q := (q + 1) / 2
  let Y := |y| + 1
  have hQ : 0 < Q := by dsimp [Q]; linarith
  have hQ1 : Q < 1 := by dsimp [Q]; linarith
  have hqQ : q < Q := by dsimp [Q]; linarith
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  apply (continuousOn_innerSeries_box Q Y hQ hQ1 hY).continuousAt
  have hfirst : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (q, t, y), p.1 ∈ Set.Icc (0 : ℝ) Q :=
    continuous_fst.continuousAt.preimage_mem_nhds (Icc_mem_nhds hq hqQ)
  have hlast : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (q, t, y), |p.2.2| < Y :=
    (continuous_abs.comp continuous_snd.snd).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by dsimp [Y]; linarith))
  filter_upwards [hfirst, hlast] with p hp hpy
  exact ⟨hp, hpy.le⟩

theorem continuousAt_squaredValue (q t y : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => squaredValue p.1 p.2.1 p.2.2) (q, t, y) := by
  exact (continuous_const.mul continuous_snd.snd).continuousAt.mul
    (Complex.continuous_normSq.continuousAt.comp (continuousAt_innerSeries q t y hq hq1))

end Erdos513.Theta
