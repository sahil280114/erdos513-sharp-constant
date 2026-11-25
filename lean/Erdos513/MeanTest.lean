/-
The averaged nonlinear test in Section12 of Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1. This file derives the algebraic and averaged remainder
penalties used before the spectral Fourier lower bound.
New formalization prepared with AI assistance.
-/
import Erdos513.CurvatureVariations
import Erdos513.ScalarComparison
import Erdos513.ThetaDerivatives
import Mathlib.Analysis.Calculus.Deriv.Star

namespace Erdos513.MeanTest

open ProductAverages
open scoped BigOperators

noncomputable def pairing (z a : ℂ) : ℝ := 2*(star z*a).re

theorem pairing_symm (z a : ℂ) : pairing z a = pairing a z := by
  simp only [pairing,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem pairing_add_left (z a b : ℂ) : pairing (z+a) b = pairing z b+pairing a b := by
  simp [pairing,add_mul,star_add]
  ring

theorem pairing_add_right (z a b : ℂ) : pairing z (a+b) = pairing z a+pairing z b := by
  simp [pairing,mul_add]

theorem pairing_sub_right (z a b : ℂ) : pairing z (a-b) = pairing z a-pairing z b := by
  simp [pairing,mul_sub]

theorem abs_pairing_le (z a : ℂ) : |pairing z a| ≤ 2*‖z‖*‖a‖ := by
  have h := Complex.abs_re_le_norm (star z*a)
  rw [norm_mul,norm_star] at h
  rw [pairing,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith

theorem normSq_add_pairing (z a : ℂ) :
    Complex.normSq (z+a) = Complex.normSq z+pairing z a+Complex.normSq a := by
  simp only [Complex.normSq_apply,pairing,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem value_error_identity (z u e : ℂ) :
    Complex.normSq (z+u+e)-Complex.normSq z-pairing z u =
      pairing z e+Complex.normSq (u+e) := by
  rw [show z+u+e=z+(u+e) by ring,normSq_add_pairing,pairing_add_right]
  ring

theorem derivative_error_identity (z zp u up e ep : ℂ) :
    pairing (z+u+e) (zp+up+ep)-pairing z zp-(pairing zp u+pairing z up) =
      pairing z ep+pairing zp e+pairing (u+e) (up+ep) := by
  simp only [pairing_add_left,pairing_add_right]
  rw [pairing_symm u zp,pairing_symm e zp]
  ring

theorem hasDerivAt_pairing {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => pairing (f y) (g y))
      (pairing f' (g x)+pairing (f x) g') x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hf.star.mul hg)
  have h2 := h.const_mul 2
  convert h2 using 1
  · rfl
  · change pairing f' (g x)+pairing (f x) g' = 2*(star f'*g x+star (f x)*g').re
    simp only [pairing,Complex.add_re]
    ring

variable {ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable def mean (f : ι → ℝ) : ℝ := (∑ i, f i)/(Fintype.card ι : ℝ)

theorem mean_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : mean f ≤ mean g := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum (fun i _ => h i)

theorem mean_add (f g : ι → ℝ) : mean (fun i => f i+g i) = mean f+mean g := by
  simp [mean,Finset.sum_add_distrib,add_div]

theorem mean_sub (f g : ι → ℝ) : mean (fun i => f i-g i) = mean f-mean g := by
  simp [mean,Finset.sum_sub_distrib,sub_div]

theorem mean_const_mul (c : ℝ) (f : ι → ℝ) : mean (fun i => c*f i) = c*mean f := by
  simp [mean,← Finset.mul_sum,mul_div_assoc]

theorem mean_const (c : ℝ) : mean (fun _ : ι => c) = c := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := (card_pos (ι:=ι)).ne'
  simp [mean,Finset.sum_const,nsmul_eq_mul]

theorem mean_norm_sq (f : ι → ℂ) : mean (fun i => ‖f i‖^2) = rms f^2 :=
  (rms_sq f).symm

theorem mean_norm (f : ι → ℂ) : mean (fun i => ‖f i‖) = meanNorm f := rfl

theorem mean_real_sq (f : ι → ℝ) : mean (fun i => f i^2) = rms (fun i => (f i : ℂ))^2 := by
  rw [rms_sq]
  unfold mean
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.norm_real,Real.norm_eq_abs]

theorem rms_le_mul_of_pointwise {f g : ι → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, ‖f i‖ ≤ c*‖g i‖) : rms f ≤ c*rms g := by
  have hl : l2 f ≤ c*l2 g := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact mul_nonneg hc (l2_nonneg g)
    · calc
        (∑ i, ‖f i‖^2) ≤ ∑ i, (c*‖g i‖)^2 :=
          Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
        _ = (c*l2 g)^2 := by simp only [mul_pow,← Finset.mul_sum,l2_sq]
  unfold rms
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hl (Real.sqrt_nonneg _)

theorem rms_pairing_le (z : ℂ) (f : ι → ℂ) :
    rms (fun i => (pairing z (f i) : ℂ)) ≤ (2*‖z‖)*rms f := by
  apply rms_le_mul_of_pointwise (by positivity)
  intro i
  simpa only [Complex.norm_real,Real.norm_eq_abs] using abs_pairing_le z (f i)

theorem rms_normSq_le {g : ι → ℂ} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ i, ‖g i‖ ≤ M) :
    rms (fun i => (Complex.normSq (g i) : ℂ)) ≤ M*rms g := by
  apply rms_le_mul_of_pointwise hM
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq]
  nlinarith [mul_le_mul_of_nonneg_right (hg i) (norm_nonneg (g i))]

theorem rms_pairing_vectors_le {f g : ι → ℂ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i, ‖f i‖ ≤ M) :
    rms (fun i => (pairing (f i) (g i) : ℂ)) ≤ (2*M)*rms g := by
  apply rms_le_mul_of_pointwise (by positivity)
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (abs_pairing_le _ _).trans (by gcongr; exact hf i)

theorem rms_value_error_le {z : ℂ} {u e : ι → ℂ} {A M : ℝ}
    (hA : ‖z‖ ≤ A) (hM : 0 ≤ M) (hg : ∀ i, ‖u i+e i‖ ≤ M) :
    rms (fun i => (Complex.normSq (z+u i+e i)-Complex.normSq z-pairing z (u i) : ℂ)) ≤
      (2*A)*rms e+M*rms (fun i => u i+e i) := by
  have heq : (fun i => (Complex.normSq (z+u i+e i)-Complex.normSq z-pairing z (u i) : ℂ)) =
      fun i => (pairing z (e i) : ℂ)+(Complex.normSq (u i+e i) : ℂ) := by
    funext i
    exact_mod_cast value_error_identity z (u i) (e i)
  rw [heq]
  calc
    _ ≤ rms (fun i => (pairing z (e i) : ℂ))+rms (fun i => (Complex.normSq (u i+e i) : ℂ)) :=
      rms_add_le _ _
    _ ≤ (2*‖z‖)*rms e+M*rms (fun i => u i+e i) :=
      add_le_add (rms_pairing_le z e) (rms_normSq_le hM hg)
    _ ≤ _ := by gcongr; exact rms_nonneg e

theorem rms_derivative_error_le {z zp : ℂ} {u up e ep : ι → ℂ} {A b M : ℝ}
    (hA : ‖z‖ ≤ A) (hb : ‖zp‖ ≤ b) (hM : 0 ≤ M) (hg : ∀ i, ‖u i+e i‖ ≤ M)
    (hactive : pairing z zp = 0) :
    rms (fun i => (pairing (z+u i+e i) (zp+up i+ep i)-
      (pairing zp (u i)+pairing z (up i)) : ℂ)) ≤
      (2*A)*rms ep+(2*b)*rms e+(2*M)*rms (fun i => up i+ep i) := by
  have heq : (fun i => (pairing (z+u i+e i) (zp+up i+ep i)-
      (pairing zp (u i)+pairing z (up i)) : ℂ)) =
      fun i => ((pairing z (ep i) : ℂ)+(pairing zp (e i) : ℂ))+
        (pairing (u i+e i) (up i+ep i) : ℂ) := by
    funext i
    have h := derivative_error_identity z zp (u i) (up i) (e i) (ep i)
    rw [hactive,sub_zero] at h
    exact_mod_cast h
  rw [heq]
  calc
    _ ≤ rms (fun i => (pairing z (ep i) : ℂ)+(pairing zp (e i) : ℂ))+
        rms (fun i => (pairing (u i+e i) (up i+ep i) : ℂ)) := rms_add_le _ _
    _ ≤ (rms (fun i => (pairing z (ep i) : ℂ))+rms (fun i => (pairing zp (e i) : ℂ)))+
        rms (fun i => (pairing (u i+e i) (up i+ep i) : ℂ)) := add_le_add (rms_add_le _ _) le_rfl
    _ ≤ (2*‖z‖)*rms ep+(2*‖zp‖)*rms e+(2*M)*rms (fun i => up i+ep i) :=
      add_le_add (add_le_add (rms_pairing_le _ _) (rms_pairing_le _ _))
        (rms_pairing_vectors_le hM hg)
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (rms_nonneg ep))
        (mul_le_mul_of_nonneg_right (by linarith) (rms_nonneg e))

noncomputable def test (C K c F d : ℝ) : ℝ := F+K*(F-C)^2+c*d^2

noncomputable def quadraticTest (z u e2 : ℂ) (ellp K c h p q : ℝ) : ℝ :=
  pairing z e2+h*‖u‖^2+K*p*(pairing z u)^2+c*q*ellp^2

theorem real_square_retention (x y : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    p*x^2-p/(1-p)*y^2 ≤ (x+y)^2 := by
  simpa only [Real.norm_eq_abs,sq_abs] using ScalarComparison.norm_sq_retention x y hp0 hp1

/-- The pointwise algebra before taking the finite average. Every square is
expanded or retained here; the errors are not presumed to satisfy identities. -/
theorem pointwise_test_lower (z u e e2 : ℂ) (d ellp : ℝ) {A K c h p q : ℝ}
    (hA : ‖z‖ ≤ A) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hh0 : 0 ≤ h) (hh1 : h < 1) (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Complex.normSq z+pairing z u+quadraticTest z u e2 ellp K c h p q -
      (2*A*‖e-e2‖+h/(1-h)*‖e‖^2+
        K*p/(1-p)*(Complex.normSq (z+u+e)-Complex.normSq z-pairing z u)^2+
        c*q/(1-q)*(d-ellp)^2) ≤
      test (Complex.normSq z) K c (Complex.normSq (z+u+e)) d := by
  have habs : |pairing z (e-e2)| ≤ 2*A*‖e-e2‖ :=
    (abs_pairing_le _ _).trans (by gcongr)
  have hlow := (abs_le.mp habs).1
  have hcentral := ScalarComparison.norm_sq_retention u e hh0 hh1
  have hexp : Complex.normSq (z+u+e) = Complex.normSq z+pairing z u+
      pairing z e2+pairing z (e-e2)+‖u+e‖^2 := by
    rw [show z+u+e=z+(u+e) by ring,normSq_add_pairing,pairing_add_right,
      pairing_sub_right,Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_eq_norm_sq]
    ring
  have hvalue := real_square_retention (pairing z u)
    (Complex.normSq (z+u+e)-Complex.normSq z-pairing z u) hp0 hp1
  rw [show pairing z u+(Complex.normSq (z+u+e)-Complex.normSq z-pairing z u) =
    Complex.normSq (z+u+e)-Complex.normSq z by ring] at hvalue
  have hderiv := real_square_retention ellp (d-ellp) hq0 hq1
  rw [show ellp+(d-ellp)=d by ring] at hderiv
  have hv := mul_le_mul_of_nonneg_left hvalue hK
  have hd := mul_le_mul_of_nonneg_left hderiv hc
  unfold test quadraticTest
  simp only [div_eq_mul_inv] at *
  nlinarith

/-- The finite average of the nonlinear test, expressed in actual RMS errors. -/
theorem mean_test_lower (z : ℂ) (u e e2 : ι → ℂ) (d ellp : ι → ℝ) {A K c h p q : ℝ}
    (hA : ‖z‖ ≤ A) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hh0 : 0 ≤ h) (hh1 : h < 1) (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Complex.normSq z+mean (fun i => pairing z (u i))+
      mean (fun i => quadraticTest z (u i) (e2 i) (ellp i) K c h p q) -
      (2*A*meanNorm (fun i => e i-e2 i)+h/(1-h)*(rms e)^2+
        K*p/(1-p)*(rms (fun i =>
          (Complex.normSq (z+u i+e i)-Complex.normSq z-pairing z (u i) : ℂ)))^2+
        c*q/(1-q)*(rms (fun i => (d i-ellp i : ℂ)))^2) ≤
      mean (fun i => test (Complex.normSq z) K c (Complex.normSq (z+u i+e i)) (d i)) := by
  have hmain := mean_mono (fun i => pointwise_test_lower z (u i) (e i) (e2 i) (d i) (ellp i)
    hA hK hc hh0 hh1 hp0 hp1 hq0 hq1)
  simpa only [mean_sub,mean_add,mean_const_mul,mean_const,mean_norm,mean_norm_sq,mean_real_sq,
    Complex.ofReal_sub] using hmain

/-- Once the actual RMS error bounds have been proved, the loss is precisely
the rational expression called `errorBudget` in the paper. -/
theorem mean_test_lower_of_error_bounds (z : ℂ) (u e e2 : ι → ℂ) (d ellp : ι → ℝ)
    {K c b p q Δ : ℝ}
    (hA : ‖z‖ ≤ ScalarComparison.amplitude) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hE : rms e ≤ (ScalarComparison.epsilon*ScalarComparison.valueSecond)*Δ)
    (h3 : meanNorm (fun i => e i-e2 i) ≤ ScalarComparison.epsilon*ScalarComparison.valueThird*Δ^2)
    (hV : rms (fun i => (Complex.normSq (z+u i+e i)-Complex.normSq z-pairing z (u i) : ℂ)) ≤
      ScalarComparison.valueError*Δ)
    (hD : rms (fun i => (d i-ellp i : ℂ)) ≤ ScalarComparison.derivativeError b*Δ) :
    Complex.normSq z+mean (fun i => pairing z (u i))+
      mean (fun i => quadraticTest z (u i) (e2 i) (ellp i) K c ScalarComparison.centralRetention p q) -
      ScalarComparison.errorBudget K c b p q*Δ^2 ≤
      mean (fun i => test (Complex.normSq z) K c (Complex.normSq (z+u i+e i)) (d i)) := by
  have hmain := mean_test_lower (h:=ScalarComparison.centralRetention) z u e e2 d ellp hA hK hc
    (by norm_num [ScalarComparison.centralRetention])
    (by norm_num [ScalarComparison.centralRetention]) hp0 hp1 hq0 hq1
  have hEc := pow_le_pow_left₀ (rms_nonneg e) hE 2
  have hVc := pow_le_pow_left₀ (rms_nonneg _) hV 2
  have hDc := pow_le_pow_left₀ (rms_nonneg _) hD 2
  have hcent : 0 ≤ ScalarComparison.centralRetention/(1-ScalarComparison.centralRetention) := by
    norm_num [ScalarComparison.centralRetention]
  have hpc : 0 ≤ K*p/(1-p) := div_nonneg (mul_nonneg hK hp0) (sub_pos.mpr hp1).le
  have hqc : 0 ≤ c*q/(1-q) := div_nonneg (mul_nonneg hc hq0) (sub_pos.mpr hq1).le
  have hpenalty :
      2*ScalarComparison.amplitude*meanNorm (fun i => e i-e2 i)+
      ScalarComparison.centralRetention/(1-ScalarComparison.centralRetention)*(rms e)^2+
      K*p/(1-p)*(rms (fun i =>
        (Complex.normSq (z+u i+e i)-Complex.normSq z-pairing z (u i) : ℂ)))^2+
      c*q/(1-q)*(rms (fun i => (d i-ellp i : ℂ)))^2 ≤
        ScalarComparison.errorBudget K c b p q*Δ^2 := by
    calc
      _ ≤ 2*ScalarComparison.amplitude*(ScalarComparison.epsilon*ScalarComparison.valueThird*Δ^2)+
          ScalarComparison.centralRetention/(1-ScalarComparison.centralRetention)*
            ((ScalarComparison.epsilon*ScalarComparison.valueSecond)*Δ)^2+
          K*p/(1-p)*(ScalarComparison.valueError*Δ)^2+
          c*q/(1-q)*(ScalarComparison.derivativeError b*Δ)^2 := by
        exact add_le_add (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num [ScalarComparison.amplitude]))
            (mul_le_mul_of_nonneg_left hEc hcent)) (mul_le_mul_of_nonneg_left hVc hpc))
          (mul_le_mul_of_nonneg_left hDc hqc)
      _ = _ := by unfold ScalarComparison.errorBudget; ring
  linarith

end Erdos513.MeanTest
