/-
The actual derivative and deficit bounds used by the two angular Taylor tests
in Section12 of Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance. Base active-angle and cap
hypotheses remain explicit; the perturbed-profile analytic bounds are proved.
-/
import Erdos513.CurvatureMeanTest
import Erdos513.TaylorCap
import Erdos513.RawSecondDerivative

namespace Erdos513.CurvatureTestCap

open ProductAverages VariationSeries CurvatureVariations CurvatureMeanTest MeanTest

theorem pairing_perturbation (z zp g gp : ℂ) (hactive : pairing z zp = 0) :
    pairing (z+g) (zp+gp) = pairing z gp+pairing zp g+pairing g gp := by
  simp only [pairing_add_left,pairing_add_right,hactive,zero_add]
  rw [pairing_symm g zp]
  ring

theorem abs_pairing_perturbation_le {z zp g gp : ℂ} {A b M N : ℝ}
    (hz : ‖z‖ ≤ A) (hzp : ‖zp‖ ≤ b) (hg : ‖g‖ ≤ M) (hgp : ‖gp‖ ≤ N)
    (hactive : pairing z zp = 0) :
    |pairing (z+g) (zp+gp)| ≤ 2*A*N+2*b*M+2*M*N := by
  have hA : 0 ≤ A := (norm_nonneg z).trans hz
  have hb : 0 ≤ b := (norm_nonneg zp).trans hzp
  have hM : 0 ≤ M := (norm_nonneg g).trans hg
  have hN : 0 ≤ N := (norm_nonneg gp).trans hgp
  rw [pairing_perturbation z zp g gp hactive]
  calc
    _ ≤ |pairing z gp|+|pairing zp g|+|pairing g gp| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 2*‖z‖*‖gp‖+2*‖zp‖*‖g‖+2*‖g‖*‖gp‖ :=
      add_le_add (add_le_add (abs_pairing_le _ _) (abs_pairing_le _ _)) (abs_pairing_le _ _)
    _ ≤ _ := by
      apply add_le_add
      · apply add_le_add
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num)) hgp
            (norm_nonneg _) (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hzp (by norm_num)) hg
            (norm_nonneg _) (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num)) hgp
          (norm_nonneg _) (by positivity)

/-- The deficit estimate needs no lower bound on the base norm. -/
theorem normSq_deficit_le {z g : ℂ} {A M : ℝ}
    (hz : ‖z‖ ≤ A) (hg : ‖g‖ ≤ M) (hMA : M ≤ A) :
    Complex.normSq z-Complex.normSq (z+g) ≤ 2*A*M-M^2 := by
  have hM : 0 ≤ M := (norm_nonneg g).trans hg
  have hA : 0 ≤ A := (norm_nonneg z).trans hz
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  by_cases hMz : M ≤ ‖z‖
  · have hrev : ‖z‖-M ≤ ‖z+g‖ := by
      have h := norm_sub_le (z+g) g
      simp only [add_sub_cancel_right] at h
      linarith
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr hMz) hrev 2
    have ha := mul_le_mul_of_nonneg_right hz hM
    nlinarith
  · have hzM : ‖z‖ ≤ M := (lt_of_not_ge hMz).le
    have hs := pow_le_pow_left₀ (norm_nonneg z) hzM 2
    have ha := mul_le_mul_of_nonneg_right hMA hM
    nlinarith [sq_nonneg ‖z+g‖]

theorem baseProfile_differentiable {w : ℂ} (hw : ‖w‖ ≤ SpectralTail.radius) :
    Differentiable ℝ (baseProfile w) :=
  fun x => (RawSecondDerivative.profile_hasDerivAt hw 0 x).differentiableAt

theorem baseProfile_deriv_differentiable {w : ℂ} (hw : ‖w‖ ≤ SpectralTail.radius) :
    Differentiable ℝ (deriv (baseProfile w)) := by
  change Differentiable ℝ (deriv (CurvatureProfiles.profile (fun _ => w) 0))
  rw [RawSecondDerivative.profile_deriv hw 0]
  intro x
  exact ((RawSpectralAnalytic.hasDerivAt_sineSeries 0 (by omega) hw
    RawSecondDerivative.coefficient_frequency_bound x).neg).differentiableAt

variable {L : ℕ} [NeZero L]

theorem fullProfile_eq_base_add_deviation (w : ℂ) (v : ZMod L → ℂ) (x : ℝ) (k : ZMod L) :
    fullProfile w v x k = baseProfile w x+deviation w v x k := by
  rw [profile_decomposition,← deviation_decomposition]
  ring

theorem fullProfile_deriv_eq {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (x : ℝ) (k : ZMod L) :
    deriv (fun y => fullProfile w v y k) x =
      deriv (baseProfile w) x+deriv (fun y => deviation w v y k) x := by
  have h := ((baseProfile_differentiable hw x).hasDerivAt).add
    ((hasDerivAt_deviation he hw hfull hv x k).differentiableAt.hasDerivAt)
  change HasDerivAt (fun y => baseProfile w y+deviation w v y k) _ x at h
  have heq : (fun y => baseProfile w y+deviation w v y k) = fun y => fullProfile w v y k := by
    funext y
    exact (fullProfile_eq_base_add_deviation w v y k).symm
  rw [heq] at h
  exact h.deriv

theorem fullProfile_differentiable {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (k : ZMod L) : Differentiable ℝ (fun y => fullProfile w v y k) := by
  intro x
  exact (hasDerivAt_fullProfile he hw hfull hv (baseProfile_differentiable hw x).hasDerivAt k).differentiableAt

theorem deviation_deriv_differentiable {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (k : ZMod L) : Differentiable ℝ (deriv (fun y => deviation w v y k)) := by
  have heq : deriv (fun y => deviation w v y k) =
      fun y => remainderSeries w v forward backward 1 1 y k := by
    funext y
    exact (hasDerivAt_deviation he hw hfull hv y k).deriv
  rw [heq]
  intro x
  exact (hasDerivAt_remainderSeries he hw hfull hv forward backward 1 1
    (by omega) (by omega) x k).differentiableAt

theorem fullProfile_deriv_differentiable {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (k : ZMod L) : Differentiable ℝ (deriv (fun y => fullProfile w v y k)) := by
  have heq : deriv (fun y => fullProfile w v y k) =
      fun y => deriv (baseProfile w) y+deriv (fun z => deviation w v z k) y := by
    funext y
    exact fullProfile_deriv_eq he hw hfull hv y k
  rw [heq]
  exact (baseProfile_deriv_differentiable hw).add (deviation_deriv_differentiable he hw hfull hv k)

theorem profileValue_differentiable {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (k : ZMod L) : Differentiable ℝ (fun y => profileValue w v y k) :=
  fun x => (Theta.hasDerivAt_normSq_real
    (fullProfile_differentiable he hw hfull hv k x).hasDerivAt).differentiableAt

theorem profileValue_deriv_pairing {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (x : ℝ) (k : ZMod L) :
    deriv (fun y => profileValue w v y k) x =
      pairing (fullProfile w v x k) (deriv (fun y => fullProfile w v y k) x) := by
  have h := (Theta.hasDerivAt_normSq_real
    (fullProfile_differentiable he hw hfull hv k x).hasDerivAt).deriv
  change deriv (fun y => Complex.normSq (fullProfile w v y k)) x = _
  rw [h]
  unfold pairing
  rw [mul_comm (star (fullProfile w v x k))]

theorem profileValue_deriv_differentiable {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (k : ZMod L) : Differentiable ℝ (deriv (fun y => profileValue w v y k)) := by
  have heq : deriv (fun y => profileValue w v y k) =
      fun y => pairing (fullProfile w v y k) (deriv (fun z => fullProfile w v z k) y) := by
    funext y
    exact profileValue_deriv_pairing he hw hfull hv y k
  rw [heq]
  intro x
  exact (hasDerivAt_pairing (fullProfile_differentiable he hw hfull hv k x).hasDerivAt
    (fullProfile_deriv_differentiable he hw hfull hv k x).hasDerivAt).differentiableAt

/-- The exact source derivative cap for the actual perturbed squared profile. -/
theorem actual_derivative_cap {w zp : ℂ} {v : ZMod L → ℂ} {x b : ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius) (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hbase : HasDerivAt (baseProfile w) zp x)
    (hA : ‖baseProfile w x‖ ≤ ScalarComparison.amplitude) (hb : ‖zp‖ ≤ b)
    (hactive : pairing (baseProfile w x) zp = 0) (k : ZMod L) :
    |deriv (fun y => profileValue w v y k) x| ≤ ScalarComparison.derivativeCap b := by
  rw [profileValue_deriv_pairing epsilon_nonneg hw hfull hv,
    fullProfile_eq_base_add_deviation,fullProfile_deriv_eq epsilon_nonneg hw hfull hv,hbase.deriv]
  have hG := actual_pointwise_variation_budgets epsilon_nonneg hw hfull hv x k
  have h := abs_pairing_perturbation_le hA hb hG.1 hG.2.1 hactive
  convert h using 1
  unfold ScalarComparison.derivativeCap ScalarComparison.valueFirst ScalarComparison.derivativeFirst
  ring

/-- The exact source deficit cap for the actual perturbed squared profile. -/
theorem actual_deficit_cap {w : ℂ} {v : ZMod L → ℂ} {x : ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius) (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hA : ‖baseProfile w x‖ ≤ ScalarComparison.amplitude) (k : ZMod L) :
    Complex.normSq (baseProfile w x)-profileValue w v x k ≤ ScalarComparison.deficitMax := by
  rw [profileValue,fullProfile_eq_base_add_deviation]
  have hG := (actual_pointwise_variation_budgets epsilon_nonneg hw hfull hv x k).1
  have h := normSq_deficit_le hA hG (by norm_num [ScalarComparison.epsilon,ScalarComparison.amplitude])
  apply h.trans
  have hb := ScalarComparison.deficit_bound
  dsimp [ScalarComparison.valueFirst] at hb
  nlinarith

theorem fullProfile_second_deriv_eq {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (x : ℝ) (k : ZMod L) :
    deriv (deriv (fun y => fullProfile w v y k)) x =
      deriv (deriv (baseProfile w)) x+deriv (deriv (fun y => deviation w v y k)) x := by
  have heq : deriv (fun y => fullProfile w v y k) =
      fun y => deriv (baseProfile w) y+deriv (fun z => deviation w v z k) y := by
    funext y
    exact fullProfile_deriv_eq he hw hfull hv y k
  rw [heq]
  exact (((baseProfile_deriv_differentiable hw x).hasDerivAt).add
    ((deviation_deriv_differentiable he hw hfull hv k x).hasDerivAt)).deriv

theorem profileValue_second_deriv_eq {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (x : ℝ) (k : ZMod L) :
    deriv (deriv (fun y => profileValue w v y k)) x =
      pairing (baseProfile w x+deviation w v x k)
        (deriv (deriv (baseProfile w)) x+deriv (deriv (fun y => deviation w v y k)) x)+
      2*Complex.normSq (deriv (baseProfile w) x+deriv (fun y => deviation w v y k) x) := by
  have h := RawSecondDerivative.second_deriv_normSq (fullProfile_differentiable he hw hfull hv k)
    ((fullProfile_differentiable he hw hfull hv k x).hasDerivAt)
    ((fullProfile_deriv_differentiable he hw hfull hv k x).hasDerivAt)
  change deriv (deriv (fun y => Complex.normSq (fullProfile w v y k))) x = _
  rw [h,fullProfile_eq_base_add_deviation,fullProfile_deriv_eq he hw hfull hv,
    fullProfile_second_deriv_eq he hw hfull hv]
  rfl

theorem abs_pairing_le_of_norm_le {z g : ℂ} {A M : ℝ} (hz : ‖z‖ ≤ A) (hg : ‖g‖ ≤ M) :
    |pairing z g| ≤ 2*A*M := by
  have hA : 0 ≤ A := (norm_nonneg z).trans hz
  exact (abs_pairing_le z g).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num)) hg (norm_nonneg _) (by positivity))

/-- Expanding the actual squared norm retains the nonnegative |G'|² term and
bounds exactly the four remaining perturbation terms. -/
theorem second_derivative_perturbation_lower {z zp zpp g gp gpp : ℂ} {A M N P : ℝ}
    (hz : ‖z‖ ≤ A) (hg : ‖g‖ ≤ M) (hgp : ‖gp‖ ≤ N) (hgpp : ‖gpp‖ ≤ P) :
    pairing z zpp+2*Complex.normSq zp-4*‖zp‖*N-2*(A*P+M*‖zpp‖+M*P) ≤
      pairing (z+g) (zpp+gpp)+2*Complex.normSq (zp+gp) := by
  have h1 := (neg_le_of_abs_le (abs_pairing_le_of_norm_le hz hgpp))
  have h2 := (neg_le_of_abs_le (abs_pairing_le_of_norm_le hg (le_refl ‖zpp‖)))
  have h3 := (neg_le_of_abs_le (abs_pairing_le_of_norm_le hg hgpp))
  have h4 := (neg_le_of_abs_le (abs_pairing_le_of_norm_le (le_refl ‖zp‖) hgp))
  rw [normSq_add_pairing]
  simp only [pairing_add_left,pairing_add_right]
  linarith [Complex.normSq_nonneg gp]

/-- The exact second-derivative perturbation allowance used by the source's
interval certificates, now for the actual infinite cyclic profile. -/
theorem actual_second_derivative_lower {w : ℂ} {v : ZMod L → ℂ} {x : ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius) (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hA : ‖baseProfile w x‖ ≤ ScalarComparison.amplitude) (k : ZMod L) :
    pairing (baseProfile w x) (deriv (deriv (baseProfile w)) x)+
      2*Complex.normSq (deriv (baseProfile w) x)-
      4*ScalarComparison.epsilon*ScalarComparison.derivativeFirst*‖deriv (baseProfile w) x‖-
      2*ScalarComparison.epsilon*(ScalarComparison.amplitude*34+
        ScalarComparison.valueFirst*‖deriv (deriv (baseProfile w)) x‖+
        ScalarComparison.epsilon*ScalarComparison.valueFirst*34) ≤
      deriv (deriv (fun y => profileValue w v y k)) x := by
  have hG := actual_pointwise_variation_budgets epsilon_nonneg hw hfull hv x k
  rw [profileValue_second_deriv_eq epsilon_nonneg hw hfull hv]
  have h := second_derivative_perturbation_lower (zp:=deriv (baseProfile w) x)
    (zpp:=deriv (deriv (baseProfile w)) x) hA hG.1 hG.2.1 hG.2.2
  convert h using 1
  unfold ScalarComparison.valueFirst ScalarComparison.derivativeFirst
  ring

/-- Once an actual curvature certificate is available on the angular window,
all remaining Taylor-cap conditions follow from the already proved source
constants and the actual perturbation bounds. -/
theorem actual_test_cap_of_curvature {w zp : ℂ} {v : ZMod L → ℂ}
    {x b d s curvature K c : ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius) (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hbase : HasDerivAt (baseProfile w) zp x)
    (hA : ‖baseProfile w x‖ ≤ ScalarComparison.amplitude) (hb : ‖zp‖ ≤ b)
    (hactive : pairing (baseProfile w x) zp = 0)
    (hd : 0 ≤ d) (hs : 0 ≤ s) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hgamma : 0 < ScalarComparison.gamma s curvature)
    (hstep : s*ScalarComparison.derivativeCap b ≤ d)
    (hbudget : K*ScalarComparison.deficitMax+c/ScalarComparison.gamma s curvature ≤ 1)
    (k : ZMod L)
    (hcurv : ∀ z ∈ Set.Icc (x-d) (x+d),
      -curvature ≤ deriv (deriv (fun y => profileValue w v y k)) z)
    (hcap : ∀ z ∈ Set.Icc (x-d) (x+d),
      profileValue w v z k ≤ Complex.normSq (baseProfile w x)) :
    test (Complex.normSq (baseProfile w x)) K c (profileValue w v x k)
      (deriv (fun y => profileValue w v y k) x) ≤ Complex.normSq (baseProfile w x) := by
  apply TaylorCap.nonlinear_test_le_cap_deriv hd hK hc hgamma
    (fun z _ => profileValue_differentiable epsilon_nonneg hw hfull hv k z)
    (fun z _ => profileValue_deriv_differentiable epsilon_nonneg hw hfull hv k z)
    hcurv hcap _ (actual_deficit_cap hw hfull hv hA k) hbudget
  rw [abs_mul,abs_of_nonneg hs]
  exact (mul_le_mul_of_nonneg_left (actual_derivative_cap hw hfull hv hbase hA hb hactive k) hs).trans hstep

end Erdos513.CurvatureTestCap
