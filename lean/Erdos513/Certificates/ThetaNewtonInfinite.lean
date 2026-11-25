import Erdos513.Certificates.ThetaNewtonBounds
import Erdos513.ThetaJointTail
import Erdos513.ThetaRootGeometry

/-! Generated exact Newton certificate data. The generator is untrusted;
each proposed integer enclosure is checked by Lean's kernel. These arithmetic
claims are connected to the actual infinite jets in ThetaNewtonInfinite. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.ThetaNewton
open Erdos513.Certificates.IntervalKernel


open Erdos513.ThetaNewtonFormulas Erdos513.ThetaJointJets
open scoped Matrix

noncomputable def actualNoise (w : ℂ) (y : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then (error .S w 1).re else
  if i = 1 then (error .S w 1).im else
  if i = 2 then (error .Sw w 1).re else
  if i = 3 then (error .Sw w 1).im else
  if i = 4 then (error .Sy w 1).re else
  if i = 5 then (error .Sy w 1).im else
  if i = 6 then (error .Sww w 1).re else
  if i = 7 then (error .Sww w 1).im else
  if i = 8 then (error .Swy w 1).re else
  if i = 9 then (error .Swy w 1).im else
  if i = 10 then (error .Syy w 1).re else
  if i = 11 then (error .Syy w 1).im else
  if i = 12 then (error .S w y).re else
  if i = 13 then (error .S w y).im else
  if i = 14 then (error .Sw w y).re else
  if i = 15 then (error .Sw w y).im else
  if i = 16 then (error .Sy w y).re else
  if i = 17 then (error .Sy w y).im else
  if i = 18 then (error .Sww w y).re else
  if i = 19 then (error .Sww w y).im else
  if i = 20 then (error .Swy w y).re else
  if i = 21 then (error .Swy w y).im else
  if i = 22 then (error .Syy w y).re else
  if i = 23 then (error .Syy w y).im else
  0

noncomputable def actualEnvironment (x : Fin 3 → ℝ) (i : ℕ) : ℝ :=
  if hi : i < 3 then x ⟨i,hi⟩ else
  if i < 27 then actualNoise ((x 0:ℂ)*Theta.arc (x 1)) (x 2) (i-3) else 0

theorem norm_curvature_le_joint {x : Fin 3 → ℝ} (hx : ThetaRoot.InBox x) :
    ‖(x 0:ℂ)*Theta.arc (x 1)‖ ≤ ThetaJointTail.radius := by
  have hq := (ThetaRoot.inBox_parameterBox hx).1
  have hq0 : 0 ≤ x 0 := (ThetaRoot.inBox_q_pos hx).le
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq0,Theta.norm_arc,mul_one]
  norm_num [ThetaJointTail.radius]
  linarith [hq.2]

theorem actual_noise_bound {x : Fin 3 → ℝ} (hx : ThetaRoot.InBox x) (i : ℕ) (hi : i < 24) :
    |actualNoise ((x 0:ℂ)*Theta.arc (x 1)) (x 2) i| < (1/10^24:ℝ) := by
  have hw := norm_curvature_le_joint hx
  have hzero (kind : Kind) := ThetaJointTail.error_coordinates kind hw (by norm_num : (1:ℝ) ∈ Set.Icc 0 1)
  have hinterior (kind : Kind) := ThetaJointTail.error_coordinates kind hw (ThetaRoot.inBox_y_unit hx)
  interval_cases i
  · simpa [actualNoise] using (hzero .S).1
  · simpa [actualNoise] using (hzero .S).2
  · simpa [actualNoise] using (hzero .Sw).1
  · simpa [actualNoise] using (hzero .Sw).2
  · simpa [actualNoise] using (hzero .Sy).1
  · simpa [actualNoise] using (hzero .Sy).2
  · simpa [actualNoise] using (hzero .Sww).1
  · simpa [actualNoise] using (hzero .Sww).2
  · simpa [actualNoise] using (hzero .Swy).1
  · simpa [actualNoise] using (hzero .Swy).2
  · simpa [actualNoise] using (hzero .Syy).1
  · simpa [actualNoise] using (hzero .Syy).2
  · simpa [actualNoise] using (hinterior .S).1
  · simpa [actualNoise] using (hinterior .S).2
  · simpa [actualNoise] using (hinterior .Sw).1
  · simpa [actualNoise] using (hinterior .Sw).2
  · simpa [actualNoise] using (hinterior .Sy).1
  · simpa [actualNoise] using (hinterior .Sy).2
  · simpa [actualNoise] using (hinterior .Sww).1
  · simpa [actualNoise] using (hinterior .Sww).2
  · simpa [actualNoise] using (hinterior .Swy).1
  · simpa [actualNoise] using (hinterior .Swy).2
  · simpa [actualNoise] using (hinterior .Syy).1
  · simpa [actualNoise] using (hinterior .Syy).2

theorem actual_tail_domain {x : Fin 3 → ℝ} (hx : ThetaRoot.InBox x) :
    TailDomain (actualEnvironment x) := by
  constructor
  · intro i hlo hhi
    have h := abs_le.mp (actual_noise_bound hx (i-3) (by omega)).le
    have hnot : ¬i < 3 := by omega
    simpa [actualEnvironment,hnot,hhi] using h
  · intro i hi
    have h3 : ¬i < 3 := by omega
    have h27 : ¬i < 27 := by omega
    simp [actualEnvironment,h3,h27]

theorem actual_parameter_center : ParameterDomain 0 (actualEnvironment center) := by
  intro i
  fin_cases i <;> norm_num [parameterRange,parameterRanges,actualEnvironment,center]

theorem actual_parameter_box {x : Fin 3 → ℝ} (hx : ThetaRoot.InBox x) :
    ParameterDomain 1 (actualEnvironment x) := by
  intro i
  have h := abs_le.mp (hx i)
  fin_cases i <;> norm_num [parameterRange,parameterRanges,actualEnvironment,center,radius] at h ⊢ <;>
    constructor <;> linarith

theorem actual_raw_term (interior : Bool) (kind : Kind) (x : Fin 3 → ℝ) :
    finiteInputTerm interior kind (actualEnvironment x) =
      full kind ((x 0:ℂ)*Theta.arc (x 1)) (if interior then x 2 else 1) := by
  rw [full_eq_finite_add_error]
  cases interior <;> cases kind <;>
    simp [finiteInputTerm,kindIndex,inputCurvature,actualEnvironment,actualNoise]

theorem actual_raw_jet (interior : Bool) (x : Fin 3 → ℝ) :
    finiteInputJet interior (actualEnvironment x) =
      actualJet ((x 0:ℂ)*Theta.arc (x 1)) (if interior then x 2 else 1) := by
  ext <;> simp [finiteInputJet,actualJet,actual_raw_term]

theorem actual_real_jet (interior : Bool) (x : Fin 3 → ℝ) :
    finiteRealJet interior (actualEnvironment x) = valueJet (x 0) (x 1) (if interior then x 2 else 1) := by
  simp [finiteRealJet,actual_raw_jet,valueJet,actualEnvironment]

theorem actual_residual_identity (x : Fin 3 → ℝ) :
    finiteResidual (actualEnvironment x) = actualResidual x := by
  simp [finiteResidual,actualResidual,actual_real_jet]

theorem actual_jacobian_identity (x : Fin 3 → ℝ) :
    finiteJacobian (actualEnvironment x) = actualJacobian x := by
  simp [finiteJacobian,actualJacobian,actual_real_jet]

theorem actual_value_identity (x : Fin 3 → ℝ) :
    (finiteRealJet false (actualEnvironment x)).R = Theta.squaredValue (x 0) (x 1) 1 := by
  rw [actual_real_jet]
  simp [valueJet,realJet,actualJet,Theta.squaredValue,Theta.innerSeries,
    full,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial]

/-- The three actual preconditioned residual coordinates fit the strict certified radius. -/
theorem actual_residual_bound (i : Fin 3) : |(J *ᵥ actualResidual center) i| ≤ eta := by
  have h := finite_residual_bound (actualEnvironment center) actual_parameter_center
    (actual_tail_domain ThetaRoot.center_inBox) i
  rw [actual_residual_identity] at h
  exact h.le

/-- All nine actual Jacobian errors are controlled uniformly on the complete root box. -/
theorem actual_jacobian_bound (x : Fin 3 → ℝ) (hx : ThetaRoot.InBox x) (i j : Fin 3) :
    |(1-J*actualJacobian x) i j| ≤ kappa/3 := by
  have h := finite_jacobian_bound (actualEnvironment x) (actual_parameter_box hx)
    (actual_tail_domain hx) i j
  rw [actual_jacobian_identity] at h
  exact h.le

/-- The original infinite active value lies in the claimed strict enclosure throughout the box. -/
theorem actual_squared_value_bounds (x : Fin 3 → ℝ) (hx : ThetaRoot.InBox x) :
    lowerNorm^2 < Theta.squaredValue (x 0) (x 1) 1 ∧
      Theta.squaredValue (x 0) (x 1) 1 < upperNorm^2 := by
  have h := finite_value_bounds (actualEnvironment x) (actual_parameter_box hx) (actual_tail_domain hx)
  simpa only [actual_value_identity] using h

end Erdos513.Certificates.ThetaNewton
