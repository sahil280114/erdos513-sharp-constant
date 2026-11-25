/-
The mean nonlinear test for the actual cyclic curvature profiles. The active
base-angle assumptions are explicit; all product identities and RMS error
estimates are discharged using the earlier analytic modules.

Based on Section12 of Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1. New formalization prepared with AI assistance.
-/
import Erdos513.MeanTest

namespace Erdos513.CurvatureMeanTest

open ProductAverages CyclicProducts VariationSeries CurvatureVariations MeanTest
open scoped BigOperators

noncomputable def baseProfile (w : ℂ) (x : ℝ) : ℂ :=
  CurvatureProfiles.profile (fun _ => w) 0 x

variable {L : ℕ} [NeZero L]

noncomputable def fullProfile (w : ℂ) (v : ZMod L → ℂ) (x : ℝ) (k : ZMod L) : ℂ :=
  cyclicProfile (fun i => w+v i) x k

noncomputable def firstVariation (w : ℂ) (v : ZMod L → ℂ) (x : ℝ) (k : ZMod L) : ℂ :=
  linearSeries w v forward backward x k

noncomputable def secondVariation (w : ℂ) (v : ZMod L → ℂ) (x : ℝ) (k : ZMod L) : ℂ :=
  quadraticSeries w v forward backward x k

noncomputable def profileValue (w : ℂ) (v : ZMod L → ℂ) (x : ℝ) (k : ZMod L) : ℝ :=
  Complex.normSq (fullProfile w v x k)

noncomputable def linearValue (w : ℂ) (v : ZMod L → ℂ) (x : ℝ) (k : ZMod L) : ℝ :=
  pairing (baseProfile w x) (firstVariation w v x k)

theorem constant_cyclicProfile (w : ℂ) (x : ℝ) (k : ZMod L) :
    cyclicProfile (fun _ => w) x k = baseProfile w x := by
  change CurvatureProfiles.profile (fun _ => w) (k.val : ℤ) x =
    CurvatureProfiles.profile (fun _ => w) 0 x
  rw [CurvatureProfiles.profile_const,CurvatureProfiles.profile_const]

theorem profile_decomposition (w : ℂ) (v : ZMod L → ℂ) (x : ℝ) (k : ZMod L) :
    fullProfile w v x k = baseProfile w x+firstVariation w v x k+error w v x k := by
  rw [error,constant_cyclicProfile]
  unfold fullProfile firstVariation
  ring

theorem deviation_decomposition (w : ℂ) (v : ZMod L → ℂ) (x : ℝ) (k : ZMod L) :
    firstVariation w v x k+error w v x k = deviation w v x k := by
  unfold firstVariation error deviation
  ring

theorem first_eq_deviation_sub_error (w : ℂ) (v : ZMod L → ℂ) (x : ℝ) (k : ZMod L) :
    firstVariation w v x k = deviation w v x k-error w v x k := by
  rw [← deviation_decomposition]
  ring

theorem hasDerivAt_deviation {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (x : ℝ) (k : ZMod L) :
    HasDerivAt (fun y => deviation w v y k) (remainderSeries w v forward backward 1 1 x k) x := by
  rw [deviation_eq_first_series he hw hfull hv]
  exact hasDerivAt_remainderSeries he hw hfull hv forward backward 1 0 (by omega) (by omega) x k

theorem hasDerivAt_error {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (x : ℝ) (k : ZMod L) :
    HasDerivAt (fun y => error w v y k) (remainderSeries w v forward backward 2 1 x k) x := by
  have heq : (fun y => error w v y k) = fun y => remainderSeries w v forward backward 2 0 y k := by
    funext y
    exact error_eq_second_series he hw hfull hv y k
  rw [heq]
  exact hasDerivAt_remainderSeries he hw hfull hv forward backward 2 0 (by omega) (by omega) x k

theorem hasDerivAt_firstVariation {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (x : ℝ) (k : ZMod L) :
    HasDerivAt (fun y => firstVariation w v y k)
      (remainderSeries w v forward backward 1 1 x k-remainderSeries w v forward backward 2 1 x k) x := by
  have heq : (fun y => firstVariation w v y k) = fun y => deviation w v y k-error w v y k := by
    funext y
    exact first_eq_deviation_sub_error w v y k
  rw [heq]
  exact (hasDerivAt_deviation he hw hfull hv x k).sub (hasDerivAt_error he hw hfull hv x k)

theorem derivative_decomposition {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (x : ℝ) (k : ZMod L) :
    deriv (fun y => firstVariation w v y k) x+deriv (fun y => error w v y k) x =
      deriv (fun y => deviation w v y k) x := by
  have h := ((hasDerivAt_firstVariation he hw hfull hv x k).differentiableAt.hasDerivAt).add
    ((hasDerivAt_error he hw hfull hv x k).differentiableAt.hasDerivAt)
  have heq : ((fun y => firstVariation w v y k)+(fun y => error w v y k)) =
      fun y => deviation w v y k := by
    funext y
    exact deviation_decomposition w v y k
  rw [heq] at h
  exact h.deriv.symm

theorem hasDerivAt_fullProfile {w zp : ℂ} {v : ZMod L → ℂ} {e x : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (hbase : HasDerivAt (baseProfile w) zp x) (k : ZMod L) :
    HasDerivAt (fun y => fullProfile w v y k)
      (zp+deriv (fun y => firstVariation w v y k) x+deriv (fun y => error w v y k) x) x := by
  have h := (hbase.add ((hasDerivAt_firstVariation he hw hfull hv x k).differentiableAt.hasDerivAt)).add
    ((hasDerivAt_error he hw hfull hv x k).differentiableAt.hasDerivAt)
  convert h using 1
  funext y
  exact profile_decomposition w v y k

theorem profileValue_deriv {w zp : ℂ} {v : ZMod L → ℂ} {e x : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (hbase : HasDerivAt (baseProfile w) zp x) (k : ZMod L) :
    deriv (fun y => profileValue w v y k) x =
      pairing (fullProfile w v x k)
        (zp+deriv (fun y => firstVariation w v y k) x+deriv (fun y => error w v y k) x) := by
  have h := (Theta.hasDerivAt_normSq_real (hasDerivAt_fullProfile he hw hfull hv hbase k)).deriv
  change deriv (fun y => Complex.normSq (fullProfile w v y k)) x = _
  rw [h]
  unfold pairing
  rw [mul_comm (star (fullProfile w v x k))]

theorem linearValue_deriv {w zp : ℂ} {v : ZMod L → ℂ} {e x : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (hbase : HasDerivAt (baseProfile w) zp x) (k : ZMod L) :
    deriv (fun y => linearValue w v y k) x =
      pairing zp (firstVariation w v x k)+
        pairing (baseProfile w x) (deriv (fun y => firstVariation w v y k) x) :=
  (hasDerivAt_pairing hbase ((hasDerivAt_firstVariation he hw hfull hv x k).differentiableAt.hasDerivAt)).deriv

theorem epsilon_nonneg : 0 ≤ ScalarComparison.epsilon := by norm_num [ScalarComparison.epsilon]

theorem norm_deviation_le {w : ℂ} {v : ZMod L → ℂ}
    (hw : ‖w‖ ≤ SpectralTail.radius) (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon) (x : ℝ) (k : ZMod L) :
    ‖firstVariation w v x k+error w v x k‖ ≤ ScalarComparison.epsilon*ScalarComparison.valueFirst := by
  rw [deviation_decomposition]
  exact (actual_pointwise_variation_budgets epsilon_nonneg hw hfull hv x k).1

/-- The value-square error is bounded with the exact `valueError` constant,
using the already proved actual cyclic profile remainders. -/
theorem value_error_budget {w : ℂ} {v : ZMod L → ℂ} {x : ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius) (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hA : ‖baseProfile w x‖ ≤ ScalarComparison.amplitude) :
    rms (fun k => (profileValue w v x k-Complex.normSq (baseProfile w x)-linearValue w v x k : ℂ)) ≤
      ScalarComparison.valueError*rms v := by
  have hM : 0 ≤ ScalarComparison.epsilon*ScalarComparison.valueFirst := by
    norm_num [ScalarComparison.epsilon,ScalarComparison.valueFirst]
  have h := rms_value_error_le hA hM (norm_deviation_le hw hfull hv x)
  have hsum : (fun k => firstVariation w v x k+error w v x k) = deviation w v x := by
    funext k
    exact deviation_decomposition w v x k
  rw [hsum] at h
  have hE := (actual_average_remainder_budgets epsilon_nonneg hw hfull hv x).1
  have hG := (actual_first_average_budgets epsilon_nonneg hw hfull hv x).1
  have heq : (fun k => (profileValue w v x k-Complex.normSq (baseProfile w x)-linearValue w v x k : ℂ)) =
      fun k => (Complex.normSq (baseProfile w x+firstVariation w v x k+error w v x k)-
        Complex.normSq (baseProfile w x)-pairing (baseProfile w x) (firstVariation w v x k) : ℂ) := by
    funext k
    rw [profileValue,profile_decomposition]
    rfl
  rw [heq]
  calc
    _ ≤ (2*ScalarComparison.amplitude)*rms (error w v x)+
        (ScalarComparison.epsilon*ScalarComparison.valueFirst)*rms (deviation w v x) := h
    _ ≤ (2*ScalarComparison.amplitude)*(ScalarComparison.epsilon*ScalarComparison.valueSecond*rms v)+
        (ScalarComparison.epsilon*ScalarComparison.valueFirst)*(ScalarComparison.valueFirst*rms v) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num [ScalarComparison.amplitude]))
        (mul_le_mul_of_nonneg_left hG hM)
    _ = _ := by unfold ScalarComparison.valueError; ring

/-- The derivative-square error is bounded with the exact `derivativeError`
constant. The active-angle hypothesis cancels the base linear derivative. -/
theorem derivative_error_budget {w zp : ℂ} {v : ZMod L → ℂ} {x b : ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius) (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hbase : HasDerivAt (baseProfile w) zp x)
    (hA : ‖baseProfile w x‖ ≤ ScalarComparison.amplitude) (hb : ‖zp‖ ≤ b)
    (hactive : pairing (baseProfile w x) zp = 0) :
    rms (fun k => (deriv (fun y => profileValue w v y k) x-
      deriv (fun y => linearValue w v y k) x : ℂ)) ≤ ScalarComparison.derivativeError b*rms v := by
  have hb0 : 0 ≤ b := (norm_nonneg zp).trans hb
  have hM : 0 ≤ ScalarComparison.epsilon*ScalarComparison.valueFirst := by
    norm_num [ScalarComparison.epsilon,ScalarComparison.valueFirst]
  have h := rms_derivative_error_le (u:=firstVariation w v x)
    (up:=fun k => deriv (fun y => firstVariation w v y k) x) (e:=error w v x)
    (ep:=fun k => deriv (fun y => error w v y k) x)
    hA hb hM (norm_deviation_le hw hfull hv x) hactive
  have hsum : (fun k => deriv (fun y => firstVariation w v y k) x+
      deriv (fun y => error w v y k) x) = fun k => deriv (fun y => deviation w v y k) x := by
    funext k
    exact derivative_decomposition epsilon_nonneg hw hfull hv x k
  rw [hsum] at h
  have hE := (actual_average_remainder_budgets epsilon_nonneg hw hfull hv x).1
  have hEp := (actual_average_remainder_budgets epsilon_nonneg hw hfull hv x).2.1
  have hGp := (actual_first_average_budgets epsilon_nonneg hw hfull hv x).2
  have heq : (fun k => (deriv (fun y => profileValue w v y k) x-
      deriv (fun y => linearValue w v y k) x : ℂ)) =
      fun k => (pairing (baseProfile w x+firstVariation w v x k+error w v x k)
        (zp+deriv (fun y => firstVariation w v y k) x+deriv (fun y => error w v y k) x)-
        (pairing zp (firstVariation w v x k)+
          pairing (baseProfile w x) (deriv (fun y => firstVariation w v y k) x)) : ℂ) := by
    funext k
    rw [profileValue_deriv epsilon_nonneg hw hfull hv hbase,
      linearValue_deriv epsilon_nonneg hw hfull hv hbase,profile_decomposition]
    simp only [Complex.ofReal_add]
  rw [heq]
  calc
    _ ≤ (2*ScalarComparison.amplitude)*rms (fun k => deriv (fun y => error w v y k) x)+
        (2*b)*rms (error w v x)+
        (2*(ScalarComparison.epsilon*ScalarComparison.valueFirst))*
          rms (fun k => deriv (fun y => deviation w v y k) x) := h
    _ ≤ (2*ScalarComparison.amplitude)*(ScalarComparison.epsilon*ScalarComparison.derivativeSecond*rms v)+
        (2*b)*(ScalarComparison.epsilon*ScalarComparison.valueSecond*rms v)+
        (2*(ScalarComparison.epsilon*ScalarComparison.valueFirst))*(ScalarComparison.derivativeFirst*rms v) := by
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hEp (by norm_num [ScalarComparison.amplitude]))
          (mul_le_mul_of_nonneg_left hE (by positivity)))
        (mul_le_mul_of_nonneg_left hGp (by positivity))
    _ = _ := by unfold ScalarComparison.derivativeError; ring

/-- The mean-test lower bound for the actual infinite cyclic profile. Every
error estimate is discharged; the base active-angle data remain explicit. -/
theorem actual_mean_test_lower {w zp : ℂ} {v : ZMod L → ℂ} {x b K c p q : ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius) (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hbase : HasDerivAt (baseProfile w) zp x)
    (hA : ‖baseProfile w x‖ ≤ ScalarComparison.amplitude) (hb : ‖zp‖ ≤ b)
    (hactive : pairing (baseProfile w x) zp = 0)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Complex.normSq (baseProfile w x)+mean (linearValue w v x)+
      mean (fun k => quadraticTest (baseProfile w x) (firstVariation w v x k) (secondVariation w v x k)
        (deriv (fun y => linearValue w v y k) x) K c ScalarComparison.centralRetention p q) -
      ScalarComparison.errorBudget K c b p q*(rms v)^2 ≤
      mean (fun k => test (Complex.normSq (baseProfile w x)) K c (profileValue w v x k)
        (deriv (fun y => profileValue w v y k) x)) := by
  have hE := (actual_average_remainder_budgets epsilon_nonneg hw hfull hv x).1
  have h3 := (actual_average_remainder_budgets epsilon_nonneg hw hfull hv x).2.2
  have hV := value_error_budget hw hfull hv hA
  have hD := derivative_error_budget hw hfull hv hbase hA hb hactive
  have hV' : rms (fun k => (Complex.normSq (baseProfile w x+firstVariation w v x k+error w v x k)-
      Complex.normSq (baseProfile w x)-pairing (baseProfile w x) (firstVariation w v x k) : ℂ)) ≤
      ScalarComparison.valueError*rms v := by
    convert hV using 1
    congr 1
    funext k
    rw [profileValue,profile_decomposition]
    rfl
  have h := mean_test_lower_of_error_bounds (baseProfile w x) (firstVariation w v x) (error w v x)
    (secondVariation w v x) (fun k => deriv (fun y => profileValue w v y k) x)
    (fun k => deriv (fun y => linearValue w v y k) x)
    hA hK hc hp0 hp1 hq0 hq1 hE h3 hV' hD
  convert h using 1
  · rfl
  · congr 1
    funext k
    rw [profileValue,profile_decomposition]

end Erdos513.CurvatureMeanTest
