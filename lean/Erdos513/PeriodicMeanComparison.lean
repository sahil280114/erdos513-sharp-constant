/-
The actual averaged nonlinear tests bound their weighted quadratic part by
the proved error budget. Section12 of Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1. New formalization prepared with AI assistance.
The theta critical equations and the global profile caps remain explicit.
-/
import Erdos513.CurvatureWindowCaps
import Erdos513.MeanCancellation

namespace Erdos513.PeriodicMeanComparison

open CurvatureMeanTest MeanTest ProductAverages

variable {L : ℕ} [NeZero L]

theorem mean_eq_realMean (f : ZMod L → ℝ) : mean f = CyclicFourier.realMean f := by
  simp only [mean,CyclicFourier.realMean,ZMod.card,div_eq_mul_inv,mul_comm]

noncomputable def quadraticMean (w : ℂ) (v : ZMod L → ℂ) (x K c p q : ℝ) : ℝ :=
  mean (fun k => quadraticTest (baseProfile w x) (firstVariation w v x k) (secondVariation w v x k)
    (deriv (fun z => linearValue w v z k) x) K c ScalarComparison.centralRetention p q)

noncomputable def weightedQuadraticMean (w : ℂ) (v : ZMod L → ℂ) (y weight : ℝ) : ℝ :=
  weight*quadraticMean w v 0 (14/5) (31/1000) (5/8) (1/4)+
    ((1-weight)/2)*(quadraticMean w v (Real.arccos (Real.sqrt y)) (1/5) (17/500) (7/10) (3/4)+
      quadraticMean w v (-Real.arccos (Real.sqrt y)) (1/5) (17/500) (7/10) (3/4))

noncomputable def nonlinearMean (C : ℝ) (w : ℂ) (v : ZMod L → ℂ) (x K c : ℝ) : ℝ :=
  mean (fun k => test C K c (profileValue w v x k) (deriv (fun z => profileValue w v z k) x))

noncomputable def weightedError (weight : ℝ) : ℝ :=
  weight*ScalarComparison.errorBudget (14/5) (31/1000) 0 (5/8) (1/4)+
    (1-weight)*ScalarComparison.errorBudget (1/5) (17/500) (6/5) (7/10) (3/4)

theorem activeWeight_unit_interval {q t y : ℝ} (hbox : Target.parameterBox q t y) :
    0 ≤ Certificates.SpectralWeight.activeWeight ((q:ℂ)*Theta.arc t) y ∧
      Certificates.SpectralWeight.activeWeight ((q:ℂ)*Theta.arc t) y ≤ 1 := by
  have h := Certificates.SpectralWeight.activeWeight_mem q t y hbox.1 hbox.2.1 hbox.2.2
  constructor <;> linarith [h.1,h.2]

theorem weightedError_le_margin {weight : ℝ} (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) :
    weightedError weight ≤ (975279/1000000:ℝ) := by
  have he0 : ScalarComparison.errorBudget (14/5) (31/1000) 0 (5/8) (1/4) ≤ (975279/1000000:ℝ) := by
    linarith [ScalarComparison.zero_angle_constants.2.2.2]
  have he1 : ScalarComparison.errorBudget (1/5) (17/500) (6/5) (7/10) (3/4) ≤ (975279/1000000:ℝ) := by
    linarith [ScalarComparison.interior_angle_constants.2.2.2]
  have h := add_le_add (mul_le_mul_of_nonneg_left he0 hw0)
    (mul_le_mul_of_nonneg_left he1 (sub_nonneg.mpr hw1))
  unfold weightedError
  nlinarith only [h]

theorem weightedError_le_one {weight : ℝ} (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) :
    weightedError weight ≤ 1 :=
  (weightedError_le_margin hw0 hw1).trans (by norm_num)

/-- Scalar aggregation with the exact error coefficients. -/
theorem weighted_lower_aggregate {C l0 lp ln Q0 Qp Qn T0 Tp Tn e0 e1 delta weight : ℝ}
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1)
    (h0 : C+l0+Q0-e0*delta ≤ T0)
    (hp : C+lp+Qp-e1*delta ≤ Tp)
    (hn : C+ln+Qn-e1*delta ≤ Tn)
    (hcancel : weight*l0+((1-weight)/2)*(lp+ln) = 0) :
    C+(weight*Q0+((1-weight)/2)*(Qp+Qn))-(weight*e0+(1-weight)*e1)*delta ≤
      weight*T0+((1-weight)/2)*(Tp+Tn) := by
  have hW : 0 ≤ (1-weight)/2 := by linarith
  have h := add_le_add (mul_le_mul_of_nonneg_left h0 hw0)
    (mul_le_mul_of_nonneg_left (add_le_add hp hn) hW)
  calc
    _ = weight*(C+l0+Q0-e0*delta)+((1-weight)/2)*
        ((C+lp+Qp-e1*delta)+(C+ln+Qn-e1*delta))-
        (weight*l0+((1-weight)/2)*(lp+ln)) := by ring
    _ = weight*(C+l0+Q0-e0*delta)+((1-weight)/2)*
        ((C+lp+Qp-e1*delta)+(C+ln+Qn-e1*delta)) := by rw [hcancel,sub_zero]
    _ ≤ _ := h

theorem actual_mean_lower_at_active {w zp : ℂ} {v : ZMod L → ℂ} {x b C K c p q : ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius) (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hbase : HasDerivAt (baseProfile w) zp x)
    (hA : ‖baseProfile w x‖ ≤ ScalarComparison.amplitude) (hb : ‖zp‖ ≤ b)
    (hactive : pairing (baseProfile w x) zp = 0) (hC : Complex.normSq (baseProfile w x) = C)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    C+mean (linearValue w v x)+quadraticMean w v x K c p q-
      ScalarComparison.errorBudget K c b p q*(rms v)^2 ≤ nonlinearMean C w v x K c := by
  have h := actual_mean_test_lower hw hfull hv hbase hA hb hactive hK hc hp0 hp1 hq0 hq1
  rw [hC] at h
  exact h

/-- Upper and lower actual tests, and cancellation of their weighted first
variation, leave precisely this quadratic comparison. -/
theorem actual_weighted_quadratic_le_budget {q t y : ℝ} {v : ZMod L → ℂ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hfull : ∀ i, ‖(q:ℂ)*Theta.arc t+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hA : ∀ x, ‖baseProfile ((q:ℂ)*Theta.arc t) x‖ ≤ ScalarComparison.amplitude)
    (hcap : ∀ x k, profileValue ((q:ℂ)*Theta.arc t) v x k ≤ (Theta.activeNorm q t)^2) :
    let w := (q:ℂ)*Theta.arc t
    let weight := Certificates.SpectralWeight.activeWeight w y
    weightedQuadraticMean w v y weight ≤ weightedError weight*(rms v)^2 := by
  dsimp only
  have hw := RawSpectral.norm_curvature_le (t:=t) hbox.1
  have hy01 : y ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hbox.2.2.1],by linarith [hbox.2.2.2]⟩
  have hweight := activeWeight_unit_interval hbox
  have hC0 : Complex.normSq (baseProfile ((q:ℂ)*Theta.arc t) 0) = (Theta.activeNorm q t)^2 := by
    rw [Complex.normSq_eq_norm_sq,ActiveAngles.norm_baseProfile_zero]
  have hCp : Complex.normSq (baseProfile ((q:ℂ)*Theta.arc t) (Real.arccos (Real.sqrt y))) =
      (Theta.activeNorm q t)^2 := by
    rw [Complex.normSq_eq_norm_sq,ActiveAngles.norm_baseProfile_active hy01 hcritical.2.1]
  have hCn : Complex.normSq (baseProfile ((q:ℂ)*Theta.arc t) (-Real.arccos (Real.sqrt y))) =
      (Theta.activeNorm q t)^2 := by
    rw [ActiveAngles.baseProfile_even]
    exact hCp
  have hbase := ActiveAngles.baseProfile_hasDerivAt_active hw hy01
  have hb := ActiveAngles.active_derivative_norm_bound hbox
  have hactive := ActiveAngles.active_pairing_zero hbox hcritical
  have hbaseNeg : HasDerivAt (baseProfile ((q:ℂ)*Theta.arc t))
      (-RawSpectral.full .Hp ((q:ℂ)*Theta.arc t) 1 y) (-Real.arccos (Real.sqrt y)) := by
    have hd : deriv (baseProfile ((q:ℂ)*Theta.arc t)) (-Real.arccos (Real.sqrt y)) =
        -RawSpectral.full .Hp ((q:ℂ)*Theta.arc t) 1 y := by
      rw [AngularWindows.deriv_at_neg_of_even (ActiveAngles.baseProfile_even _),hbase.deriv]
    simpa only [hd] using (CurvatureTestCap.baseProfile_differentiable hw (-Real.arccos (Real.sqrt y))).hasDerivAt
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
  have h0 := actual_mean_lower_at_active (K:=14/5) (c:=31/1000) (p:=5/8) (q:=1/4) (b:=0)
    hw hfull hv (ActiveAngles.baseProfile_hasDerivAt_zero hw) (hA 0)
    (by simp) (by simp [pairing]) hC0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp := actual_mean_lower_at_active (K:=1/5) (c:=17/500) (p:=7/10) (q:=3/4) (b:=6/5)
    hw hfull hv hbase (hA _) hb hactive hCp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hn := actual_mean_lower_at_active (K:=1/5) (c:=17/500) (p:=7/10) (q:=3/4) (b:=6/5)
    hw hfull hv hbaseNeg (hA _) hbNeg hactiveNeg hCn
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcancel := MeanCancellation.weighted_mean_linearValue_zero hbox hcritical epsilon_nonneg hfull hv
  dsimp only at hcancel
  simp_rw [← mean_eq_realMean] at hcancel
  have hlo := weighted_lower_aggregate hweight.1 hweight.2 h0 hp hn hcancel
  have hhi := CurvatureWindowCaps.actual_weighted_mean_test_cap hbox hcritical hfull hv hA hcap
    hweight.1 hweight.2
  have hboth := hlo.trans (by simpa only [nonlinearMean] using hhi)
  change weightedQuadraticMean _ _ _ _ ≤ weightedError _*(rms v)^2
  unfold weightedQuadraticMean weightedError
  linarith only [hboth]

theorem actual_weighted_quadratic_le_margin {q t y : ℝ} {v : ZMod L → ℂ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hfull : ∀ i, ‖(q:ℂ)*Theta.arc t+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hA : ∀ x, ‖baseProfile ((q:ℂ)*Theta.arc t) x‖ ≤ ScalarComparison.amplitude)
    (hcap : ∀ x k, profileValue ((q:ℂ)*Theta.arc t) v x k ≤ (Theta.activeNorm q t)^2) :
    weightedQuadraticMean ((q:ℂ)*Theta.arc t) v y
      (Certificates.SpectralWeight.activeWeight ((q:ℂ)*Theta.arc t) y) ≤
      (975279/1000000:ℝ)*(rms v)^2 := by
  have hw := activeWeight_unit_interval hbox
  exact (actual_weighted_quadratic_le_budget hbox hcritical hfull hv hA hcap).trans
    (mul_le_mul_of_nonneg_right (weightedError_le_margin hw.1 hw.2) (sq_nonneg _))

theorem actual_weighted_quadratic_le_rms_sq {q t y : ℝ} {v : ZMod L → ℂ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hfull : ∀ i, ‖(q:ℂ)*Theta.arc t+v i‖ ≤ SpectralTail.radius)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hA : ∀ x, ‖baseProfile ((q:ℂ)*Theta.arc t) x‖ ≤ ScalarComparison.amplitude)
    (hcap : ∀ x k, profileValue ((q:ℂ)*Theta.arc t) v x k ≤ (Theta.activeNorm q t)^2) :
    weightedQuadraticMean ((q:ℂ)*Theta.arc t) v y
      (Certificates.SpectralWeight.activeWeight ((q:ℂ)*Theta.arc t) y) ≤ (rms v)^2 := by
  exact (actual_weighted_quadratic_le_margin hbox hcritical hfull hv hA hcap).trans
    (by nlinarith [sq_nonneg (rms v)])

end Erdos513.PeriodicMeanComparison
