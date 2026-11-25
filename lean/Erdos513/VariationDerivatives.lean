/-
Angular derivatives of the actual infinite remainder series. This discharges
the derivative interpretation of the explicit phase multipliers in
VariationSeries, using uniform summable derivative bounds.
-/
import Erdos513.VariationSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Erdos513.VariationSeries

open ProductAverages CyclicProducts

theorem hasDerivAt_phase (n : ℕ) (x : ℝ) :
    HasDerivAt (CurvatureProfiles.phase n)
      ((((2*(n:ℝ)+1:ℝ):ℂ)*Complex.I)*CurvatureProfiles.phase n x) x := by
  have h := (((hasDerivAt_id x).const_mul (2*(n:ℝ)+1)).ofReal_comp.mul_const Complex.I).cexp
  convert h using 1
  · rfl
  · simp only [CurvatureProfiles.phase,mul_one,id_eq]
    ring

theorem hasDerivAt_phase_neg (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => CurvatureProfiles.phase n (-y))
      (-(((2*(n:ℝ)+1:ℝ):ℂ)*Complex.I)*CurvatureProfiles.phase n (-x)) x := by
  have h := (((hasDerivAt_id x).neg.const_mul (2*(n:ℝ)+1)).ofReal_comp.mul_const Complex.I).cexp
  convert h using 1
  · rfl
  · simp only [CurvatureProfiles.phase,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one,
      id_eq,Pi.neg_apply]
    ring

theorem hasDerivAt_plusWeight (n j : ℕ) (x : ℝ) :
    HasDerivAt (plusWeight n j) (plusWeight n (j+1) x) x := by
  have h := (hasDerivAt_phase n x).const_mul ((((2*(n:ℝ)+1:ℝ):ℂ)*Complex.I)^j)
  convert h using 1
  · rfl
  · simp only [plusWeight,pow_succ]
    ring

theorem hasDerivAt_minusWeight (n j : ℕ) (x : ℝ) :
    HasDerivAt (minusWeight n j) (minusWeight n (j+1) x) x := by
  have h := (hasDerivAt_phase_neg n x).const_mul ((-(((2*(n:ℝ)+1:ℝ):ℂ)*Complex.I))^j)
  convert h using 1
  · rfl
  · simp only [minusWeight,pow_succ]
    ring

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem hasDerivAt_pairRemainder (w : ℂ) (v : ι → ℂ) (τp τm : ℕ → ι ≃ ι)
    (r j n : ℕ) (x : ℝ) (k : ι) :
    HasDerivAt (fun y => pairRemainder w v τp τm r j n y k)
      (pairRemainder w v τp τm r (j+1) n x k) x := by
  exact ((hasDerivAt_plusWeight n j x).mul_const (weightedRemainder w v τp n r k)).add
    ((hasDerivAt_minusWeight n j x).mul_const (weightedRemainder w v τm n r k))

/-- Differentiation under the complete infinite series, with the actual
Gaussian-binomial majorant already proved summable. -/
theorem hasDerivAt_remainderSeries {w : ℂ} {v : ι → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (τp τm : ℕ → ι ≃ ι) (r j : ℕ) (hr : r ≤ 3) (hj : j+1 ≤ 2) (x : ℝ) (k : ι) :
    HasDerivAt (fun y => remainderSeries w v τp τm r j y k)
      (remainderSeries w v τp τm r (j+1) x k) x := by
  exact hasDerivAt_tsum
    ((summable_variation (j+1) r hj hr).mul_right (e^r))
    (fun n y => hasDerivAt_pairRemainder w v τp τm r j (n+1) y k)
    (fun n y => norm_pairRemainder_le he hw hfull hv τp τm r (j+1) (n+1) y k)
    (summable_pairRemainder he hw hfull hv τp τm r j hr (by omega) 0 k) x

theorem deriv_remainderSeries {w : ℂ} {v : ι → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (τp τm : ℕ → ι ≃ ι) (r j : ℕ) (hr : r ≤ 3) (hj : j+1 ≤ 2) (x : ℝ) (k : ι) :
    deriv (fun y => remainderSeries w v τp τm r j y k) x =
      remainderSeries w v τp τm r (j+1) x k :=
  (hasDerivAt_remainderSeries he hw hfull hv τp τm r j hr hj x k).deriv

/-- The second-order remainder has exactly the paper's RMS derivative bound;
the left side is Lean's actual analytic derivative. -/
theorem rms_deriv_second_remainder_le {w : ℂ} {v : ι → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (τp τm : ℕ → ι ≃ ι) (x : ℝ) :
    rms (fun k => deriv (fun y => remainderSeries w v τp τm 2 0 y k) x) ≤
      e*(111/10)*rms v := by
  have heq : (fun k => deriv (fun y => remainderSeries w v τp τm 2 0 y k) x) =
      remainderSeries w v τp τm 2 1 x := by
    funext k
    exact deriv_remainderSeries he hw hfull hv τp τm 2 0 (by omega) (by omega) x k
  rw [heq]
  exact (three_average_budgets he hw hfull hv τp τm x).2.1

end Erdos513.VariationSeries
