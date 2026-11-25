/-
Actual nonlinear test caps on the zero and signed interior angular windows
of Section12, Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
The critical equations and global base/perturbed profile caps remain explicit.
The interval certificates, derivative bounds, and Taylor steps are discharged.
New formalization prepared with AI assistance.
-/
import Erdos513.CurvatureTestCap
import Erdos513.ActiveAngles
import Erdos513.Certificates.SpectralWindowInfinite

namespace Erdos513.CurvatureWindowCaps

open CurvatureMeanTest CurvatureTestCap MeanTest CurvatureVariations

theorem baseProfile_abs (w : ℂ) (x : ℝ) : baseProfile w |x| = baseProfile w x := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx),ActiveAngles.baseProfile_even]

theorem baseProfile_eq_raw_cos_sq (w : ℂ) {x : ℝ}
    (hx : x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)) :
    baseProfile w x = RawSpectral.full .H w 1 (Real.cos x^2) := by
  have h := ActiveAngles.baseProfile_eq_raw w (Theta.cos_sq_mem x)
  rw [AngularWindows.arccos_sqrt_cos_sq hx,baseProfile_abs] at h
  exact h

theorem norm_baseProfile_deriv_cos_sq {w : ℂ} (hw : ‖w‖ ≤ SpectralTail.radius) {x : ℝ}
    (hx : x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)) :
    ‖deriv (baseProfile w) x‖ = ‖RawSpectral.full .Hp w 1 (Real.cos x^2)‖ := by
  have h := (ActiveAngles.baseProfile_hasDerivAt_active hw (Theta.cos_sq_mem x)).deriv
  rw [AngularWindows.arccos_sqrt_cos_sq hx] at h
  by_cases hx0 : 0 ≤ x
  · rw [abs_of_nonneg hx0] at h
    rw [h]
  · rw [abs_of_neg (lt_of_not_ge hx0),
      AngularWindows.deriv_at_neg_of_even (ActiveAngles.baseProfile_even w)] at h
    simpa only [norm_neg] using congrArg norm h

theorem normSq_baseProfile_deriv_cos_sq {w : ℂ} (hw : ‖w‖ ≤ SpectralTail.radius) {x : ℝ}
    (hx : x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)) :
    Complex.normSq (deriv (baseProfile w) x) =
      Complex.normSq (RawSpectral.full .Hp w 1 (Real.cos x^2)) := by
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_baseProfile_deriv_cos_sq hw hx]

theorem baseProfile_second_deriv_cos_sq {w : ℂ} (hw : ‖w‖ ≤ SpectralTail.radius) {x : ℝ}
    (hx : x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)) :
    deriv (deriv (baseProfile w)) x = RawSecondDerivative.hSecond w (Real.cos x^2) :=
  AngularWindows.profile_second_deriv_cos_sq hw 0 hx

variable {L : ℕ} [NeZero L]

/-- The certified raw lower margin bounds the actual perturbed second
derivative, including at negative angles. -/
theorem actual_second_derivative_lower_raw {w : ℂ} {v : ZMod L → ℂ} {x : ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius) (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hA : ‖baseProfile w x‖ ≤ ScalarComparison.amplitude)
    (hx : x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)) (k : ZMod L) :
    Certificates.SpectralWindows.baseCurvatureLower w (Real.cos x^2) ≤
      deriv (deriv (fun z => profileValue w v z k)) x := by
  have h := actual_second_derivative_lower hw hfull hv hA k
  rw [baseProfile_eq_raw_cos_sq w hx,baseProfile_second_deriv_cos_sq hw hx,
    norm_baseProfile_deriv_cos_sq hw hx,normSq_baseProfile_deriv_cos_sq hw hx] at h
  exact h

theorem actual_zero_window_curvature {q t : ℝ} {v : ZMod L → ℂ} {x : ℝ}
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (hfull : ∀ i, ‖(q:ℂ)*Theta.arc t+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hA : ‖baseProfile ((q:ℂ)*Theta.arc t) x‖ ≤ ScalarComparison.amplitude)
    (hx : |x| ≤ (3/20:ℝ)) (k : ZMod L) :
    (-6:ℝ) ≤ deriv (deriv (fun z => profileValue ((q:ℂ)*Theta.arc t) v z k)) x :=
  (Certificates.SpectralWindows.zero_window_curvature_lower q t (Real.cos x^2)
    hq ht (AngularWindows.zero_window_y hx)).le.trans
    (actual_second_derivative_lower_raw (RawSpectral.norm_curvature_le hq) hfull hv hA
      (AngularWindows.zero_window_central hx) k)

theorem signed_interior_window_central {x a : ℝ}
    (ha : a ∈ Set.Icc (-(Real.pi/4)) (Real.pi/4)) (hx : |x-a| ≤ (7/100:ℝ)) :
    x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hx
  constructor <;> linarith [ha.1,ha.2,Real.pi_gt_three]

theorem actual_interior_window_curvature {q t a : ℝ} {v : ZMod L → ℂ} {x : ℝ}
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (ha : a ∈ Set.Icc (-(Real.pi/4)) (Real.pi/4))
    (hay : Real.cos a^2 ∈ Set.Icc (633/1000:ℝ) (643/1000:ℝ))
    (hfull : ∀ i, ‖(q:ℂ)*Theta.arc t+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hA : ‖baseProfile ((q:ℂ)*Theta.arc t) x‖ ≤ ScalarComparison.amplitude)
    (hx : |x-a| ≤ (7/100:ℝ)) (k : ZMod L) :
    (-14:ℝ) ≤ deriv (deriv (fun z => profileValue ((q:ℂ)*Theta.arc t) v z k)) x :=
  (Certificates.SpectralWindows.interior_window_curvature_lower q t (Real.cos x^2)
    hq ht (AngularWindows.interior_window_y hay hx)).le.trans
    (actual_second_derivative_lower_raw (RawSpectral.norm_curvature_le hq) hfull hv hA
      (signed_interior_window_central ha hx) k)

/-- The zero-angle nonlinear cap with every numeric and analytic window
condition discharged. Only the actual base and perturbed caps are inputs. -/
theorem actual_zero_test_cap {q t : ℝ} {v : ZMod L → ℂ}
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (hfull : ∀ i, ‖(q:ℂ)*Theta.arc t+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hA : ∀ x, ‖baseProfile ((q:ℂ)*Theta.arc t) x‖ ≤ ScalarComparison.amplitude)
    (hcap : ∀ x k, profileValue ((q:ℂ)*Theta.arc t) v x k ≤ (Theta.activeNorm q t)^2)
    (k : ZMod L) :
    test ((Theta.activeNorm q t)^2) (14/5) (31/1000)
      (profileValue ((q:ℂ)*Theta.arc t) v 0 k)
      (deriv (fun z => profileValue ((q:ℂ)*Theta.arc t) v z k) 0) ≤ (Theta.activeNorm q t)^2 := by
  have hw := RawSpectral.norm_curvature_le (t:=t) hq
  have hC : Complex.normSq (baseProfile ((q:ℂ)*Theta.arc t) 0) = (Theta.activeNorm q t)^2 := by
    rw [Complex.normSq_eq_norm_sq,ActiveAngles.norm_baseProfile_zero]
  have h := actual_test_cap_of_curvature (x:=0) (b:=0) (d:=3/20) (s:=1/6) (curvature:=6)
    (K:=14/5) (c:=31/1000) hw hfull hv (ActiveAngles.baseProfile_hasDerivAt_zero hw)
    (hA 0) (by simp) (by simp [pairing]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ScalarComparison.zero_angle_constants.1 ScalarComparison.zero_angle_constants.2.1.le
    ScalarComparison.zero_angle_constants.2.2.1.le k
    (fun z hz => actual_zero_window_curvature hq ht hfull hv (hA z)
      (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩) k)
    (fun z _ => by rw [hC]; exact hcap z k)
  simpa only [hC] using h

/-- General signed interior-angle cap. The base stationarity and angle facts
are supplied by the critical equations in the subsequent specialization. -/
theorem actual_signed_interior_test_cap {q t a : ℝ} {zp : ℂ} {v : ZMod L → ℂ}
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (ha : a ∈ Set.Icc (-(Real.pi/4)) (Real.pi/4))
    (hay : Real.cos a^2 ∈ Set.Icc (633/1000:ℝ) (643/1000:ℝ))
    (hbase : HasDerivAt (baseProfile ((q:ℂ)*Theta.arc t)) zp a)
    (hb : ‖zp‖ ≤ (6/5:ℝ))
    (hactive : pairing (baseProfile ((q:ℂ)*Theta.arc t) a) zp = 0)
    (hequal : ‖baseProfile ((q:ℂ)*Theta.arc t) a‖ = Theta.activeNorm q t)
    (hfull : ∀ i, ‖(q:ℂ)*Theta.arc t+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hA : ∀ x, ‖baseProfile ((q:ℂ)*Theta.arc t) x‖ ≤ ScalarComparison.amplitude)
    (hcap : ∀ x k, profileValue ((q:ℂ)*Theta.arc t) v x k ≤ (Theta.activeNorm q t)^2)
    (k : ZMod L) :
    test ((Theta.activeNorm q t)^2) (1/5) (17/500)
      (profileValue ((q:ℂ)*Theta.arc t) v a k)
      (deriv (fun z => profileValue ((q:ℂ)*Theta.arc t) v z k) a) ≤ (Theta.activeNorm q t)^2 := by
  have hw := RawSpectral.norm_curvature_le (t:=t) hq
  have hC : Complex.normSq (baseProfile ((q:ℂ)*Theta.arc t) a) = (Theta.activeNorm q t)^2 := by
    rw [Complex.normSq_eq_norm_sq,hequal]
  have h := actual_test_cap_of_curvature (x:=a) (b:=6/5) (d:=7/100) (s:=7/100) (curvature:=14)
    (K:=1/5) (c:=17/500) hw hfull hv hbase (hA a) hb hactive
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ScalarComparison.interior_angle_constants.1 ScalarComparison.interior_angle_constants.2.1.le
    ScalarComparison.interior_angle_constants.2.2.1.le k
    (fun z hz => actual_interior_window_curvature hq ht ha hay hfull hv (hA z)
      (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩) k)
    (fun z _ => by rw [hC]; exact hcap z k)
  simpa only [hC] using h

/-- Both interior active-angle caps, with stationarity, equal values and the
base derivative norm obtained from the actual critical equations. -/
theorem actual_interior_test_caps {q t y : ℝ} {v : ZMod L → ℂ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hfull : ∀ i, ‖(q:ℂ)*Theta.arc t+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hA : ∀ x, ‖baseProfile ((q:ℂ)*Theta.arc t) x‖ ≤ ScalarComparison.amplitude)
    (hcap : ∀ x k, profileValue ((q:ℂ)*Theta.arc t) v x k ≤ (Theta.activeNorm q t)^2)
    (k : ZMod L) :
    test ((Theta.activeNorm q t)^2) (1/5) (17/500)
      (profileValue ((q:ℂ)*Theta.arc t) v (Real.arccos (Real.sqrt y)) k)
      (deriv (fun z => profileValue ((q:ℂ)*Theta.arc t) v z k) (Real.arccos (Real.sqrt y))) ≤
        (Theta.activeNorm q t)^2 ∧
    test ((Theta.activeNorm q t)^2) (1/5) (17/500)
      (profileValue ((q:ℂ)*Theta.arc t) v (-Real.arccos (Real.sqrt y)) k)
      (deriv (fun z => profileValue ((q:ℂ)*Theta.arc t) v z k) (-Real.arccos (Real.sqrt y))) ≤
        (Theta.activeNorm q t)^2 := by
  have hw := RawSpectral.norm_curvature_le (t:=t) hbox.1
  have hy01 : y ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hbox.2.2.1],by linarith [hbox.2.2.2]⟩
  have ha := AngularWindows.active_angle_bounds hbox.2.2
  have hap : Real.arccos (Real.sqrt y) ∈ Set.Icc (-(Real.pi/4)) (Real.pi/4) :=
    ⟨by linarith [ha.1,Real.pi_pos],ha.2⟩
  have han : -Real.arccos (Real.sqrt y) ∈ Set.Icc (-(Real.pi/4)) (Real.pi/4) :=
    ⟨by linarith [ha.2],by linarith [ha.1,Real.pi_pos]⟩
  have hyp : Real.cos (Real.arccos (Real.sqrt y))^2 ∈ Set.Icc (633/1000:ℝ) (643/1000:ℝ) := by
    rw [ActiveAngles.cos_sq_active hy01]
    exact hbox.2.2
  have hyn : Real.cos (-Real.arccos (Real.sqrt y))^2 ∈ Set.Icc (633/1000:ℝ) (643/1000:ℝ) := by
    simpa only [Real.cos_neg] using hyp
  have hbase := ActiveAngles.baseProfile_hasDerivAt_active hw hy01
  have hb := ActiveAngles.active_derivative_norm_bound hbox
  have hactive := ActiveAngles.active_pairing_zero hbox hcritical
  have hequal := ActiveAngles.norm_baseProfile_active hy01 hcritical.2.1
  have hbaseNeg : HasDerivAt (baseProfile ((q:ℂ)*Theta.arc t))
      (-RawSpectral.full .Hp ((q:ℂ)*Theta.arc t) 1 y) (-Real.arccos (Real.sqrt y)) := by
    have hd : deriv (baseProfile ((q:ℂ)*Theta.arc t)) (-Real.arccos (Real.sqrt y)) =
        -RawSpectral.full .Hp ((q:ℂ)*Theta.arc t) 1 y := by
      rw [AngularWindows.deriv_at_neg_of_even (ActiveAngles.baseProfile_even _),hbase.deriv]
    simpa only [hd] using (baseProfile_differentiable hw (-Real.arccos (Real.sqrt y))).hasDerivAt
  have hbNeg : ‖-RawSpectral.full .Hp ((q:ℂ)*Theta.arc t) 1 y‖ ≤ (6/5:ℝ) := by
    simpa only [norm_neg] using hb
  have hactiveNeg : pairing (baseProfile ((q:ℂ)*Theta.arc t) (-Real.arccos (Real.sqrt y)))
      (-RawSpectral.full .Hp ((q:ℂ)*Theta.arc t) 1 y) = 0 := by
    calc
      _ = -pairing (baseProfile ((q:ℂ)*Theta.arc t) (Real.arccos (Real.sqrt y)))
          (RawSpectral.full .Hp ((q:ℂ)*Theta.arc t) 1 y) := by
        rw [ActiveAngles.baseProfile_even]
        simp [pairing]
        ring
      _ = 0 := by rw [hactive,neg_zero]
  have hequalNeg : ‖baseProfile ((q:ℂ)*Theta.arc t) (-Real.arccos (Real.sqrt y))‖ =
      Theta.activeNorm q t := by
    rw [ActiveAngles.baseProfile_even]
    exact hequal
  exact ⟨actual_signed_interior_test_cap hbox.1 hbox.2.1 hap hyp hbase hb hactive hequal hfull hv hA hcap k,
    actual_signed_interior_test_cap hbox.1 hbox.2.1 han hyn hbaseNeg hbNeg hactiveNeg hequalNeg hfull hv hA hcap k⟩

/-- All three normalized mean test caps for the actual cyclic profiles. -/
theorem actual_three_mean_test_caps {q t y : ℝ} {v : ZMod L → ℂ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hfull : ∀ i, ‖(q:ℂ)*Theta.arc t+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hA : ∀ x, ‖baseProfile ((q:ℂ)*Theta.arc t) x‖ ≤ ScalarComparison.amplitude)
    (hcap : ∀ x k, profileValue ((q:ℂ)*Theta.arc t) v x k ≤ (Theta.activeNorm q t)^2) :
    mean (fun k => test ((Theta.activeNorm q t)^2) (14/5) (31/1000)
      (profileValue ((q:ℂ)*Theta.arc t) v 0 k)
      (deriv (fun z => profileValue ((q:ℂ)*Theta.arc t) v z k) 0)) ≤ (Theta.activeNorm q t)^2 ∧
    mean (fun k => test ((Theta.activeNorm q t)^2) (1/5) (17/500)
      (profileValue ((q:ℂ)*Theta.arc t) v (Real.arccos (Real.sqrt y)) k)
      (deriv (fun z => profileValue ((q:ℂ)*Theta.arc t) v z k) (Real.arccos (Real.sqrt y)))) ≤
        (Theta.activeNorm q t)^2 ∧
    mean (fun k => test ((Theta.activeNorm q t)^2) (1/5) (17/500)
      (profileValue ((q:ℂ)*Theta.arc t) v (-Real.arccos (Real.sqrt y)) k)
      (deriv (fun z => profileValue ((q:ℂ)*Theta.arc t) v z k) (-Real.arccos (Real.sqrt y)))) ≤
        (Theta.activeNorm q t)^2 := by
  have h0 := mean_mono (actual_zero_test_cap hbox.1 hbox.2.1 hfull hv hA hcap)
  have hp := mean_mono (fun k => (actual_interior_test_caps hbox hcritical hfull hv hA hcap k).1)
  have hn := mean_mono (fun k => (actual_interior_test_caps hbox hcritical hfull hv hA hcap k).2)
  rw [mean_const] at h0 hp hn
  exact ⟨h0,hp,hn⟩

/-- The weighted mean cap used by the spectral comparison. No evenness of the
perturbed profiles is assumed: the positive and negative tests were proved
separately above. -/
theorem actual_weighted_mean_test_cap {q t y weight : ℝ} {v : ZMod L → ℂ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hfull : ∀ i, ‖(q:ℂ)*Theta.arc t+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hA : ∀ x, ‖baseProfile ((q:ℂ)*Theta.arc t) x‖ ≤ ScalarComparison.amplitude)
    (hcap : ∀ x k, profileValue ((q:ℂ)*Theta.arc t) v x k ≤ (Theta.activeNorm q t)^2)
    (hweight0 : 0 ≤ weight) (hweight1 : weight ≤ 1) :
    weight*mean (fun k => test ((Theta.activeNorm q t)^2) (14/5) (31/1000)
      (profileValue ((q:ℂ)*Theta.arc t) v 0 k)
      (deriv (fun z => profileValue ((q:ℂ)*Theta.arc t) v z k) 0))+
    ((1-weight)/2)*(mean (fun k => test ((Theta.activeNorm q t)^2) (1/5) (17/500)
      (profileValue ((q:ℂ)*Theta.arc t) v (Real.arccos (Real.sqrt y)) k)
      (deriv (fun z => profileValue ((q:ℂ)*Theta.arc t) v z k) (Real.arccos (Real.sqrt y))))+
      mean (fun k => test ((Theta.activeNorm q t)^2) (1/5) (17/500)
      (profileValue ((q:ℂ)*Theta.arc t) v (-Real.arccos (Real.sqrt y)) k)
      (deriv (fun z => profileValue ((q:ℂ)*Theta.arc t) v z k) (-Real.arccos (Real.sqrt y))))) ≤
        (Theta.activeNorm q t)^2 := by
  obtain ⟨h0,hp,hn⟩ := actual_three_mean_test_caps hbox hcritical hfull hv hA hcap
  have hsum := add_le_add hp hn
  have hW : 0 ≤ (1-weight)/2 := by linarith
  have h := add_le_add (mul_le_mul_of_nonneg_left h0 hweight0)
    (mul_le_mul_of_nonneg_left hsum hW)
  nlinarith

end Erdos513.CurvatureWindowCaps
