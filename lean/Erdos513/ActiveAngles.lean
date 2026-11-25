/-
Actual value and stationarity identities at the three active angles in
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1, Section12.
The theta critical equations remain explicit. No existence or uniqueness of
their solution is asserted here.
-/
import Erdos513.ActiveGradients
import Erdos513.AngularWindows
import Erdos513.CurvatureMeanTest

namespace Erdos513.ActiveAngles

open CurvatureMeanTest

noncomputable section

theorem baseProfile_eq_curvatureSeries (w : ℂ) (x : ℝ) :
    baseProfile w x = ((2*Real.cos x:ℝ):ℂ)*Theta.curvatureSeries w (Real.cos x^2) := by
  rw [baseProfile,CurvatureProfiles.profile_const,Theta.curvatureSeries,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [Theta.cos_odd]
  push_cast
  ring

theorem normSq_baseProfile (q t x : ℝ) :
    Complex.normSq (baseProfile ((q:ℂ)*Theta.arc t) x) =
      Theta.squaredValue q t (Real.cos x^2) := by
  rw [baseProfile_eq_curvatureSeries,Complex.normSq_mul,
    Theta.curvatureSeries_eq_innerSeries]
  simp only [Complex.normSq_ofReal,Theta.squaredValue]
  ring

theorem cos_sq_active {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    Real.cos (Real.arccos (Real.sqrt y))^2 = y := by
  rw [Real.cos_arccos]
  · exact Real.sq_sqrt hy.1
  · linarith [Real.sqrt_nonneg y]
  · exact (Real.sqrt_le_one).mpr hy.2

theorem baseProfile_eq_raw (w : ℂ) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    baseProfile w (Real.arccos (Real.sqrt y)) = RawSpectral.full .H w 1 y :=
  (RawSpectral.full_H_eq_profile w 1 hy 0).symm

theorem raw_Hp_one (w : ℂ) (X : ℝ) : RawSpectral.full .Hp w X 1 = 0 := by
  simp [RawSpectral.full,RawSpectral.term,RawSpectral.coefficient,SpectralPolynomials.sinTerm]

theorem baseProfile_hasDerivAt_zero {w : ℂ} (hw : ‖w‖ ≤ SpectralTail.radius) :
    HasDerivAt (baseProfile w) 0 0 := by
  have h := RawSpectralAnalytic.profile_hasDerivAt_rawHp hw 1 (by norm_num : (1:ℝ)∈Set.Icc 0 1) 0
  simpa [raw_Hp_one,baseProfile] using! h

theorem baseProfile_hasDerivAt_active {w : ℂ} {y : ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (baseProfile w) (RawSpectral.full .Hp w 1 y) (Real.arccos (Real.sqrt y)) :=
  RawSpectralAnalytic.profile_hasDerivAt_rawHp hw 1 hy 0

theorem norm_baseProfile_zero (q t : ℝ) :
    ‖baseProfile ((q:ℂ)*Theta.arc t) 0‖ = Theta.activeNorm q t := by
  have h := normSq_baseProfile q t 0
  simp only [Real.cos_zero,one_pow] at h
  unfold Theta.activeNorm
  rw [← h,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem norm_baseProfile_active {q t y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1)
    (heq : Theta.squaredValue q t 1 = Theta.squaredValue q t y) :
    ‖baseProfile ((q:ℂ)*Theta.arc t) (Real.arccos (Real.sqrt y))‖ = Theta.activeNorm q t := by
  have h := normSq_baseProfile q t (Real.arccos (Real.sqrt y))
  rw [cos_sq_active hy] at h
  unfold Theta.activeNorm
  rw [heq,← h,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem baseProfile_even (w : ℂ) (x : ℝ) : baseProfile w (-x) = baseProfile w x :=
  AngularWindows.constant_profile_even w 0 x

theorem normSq_hasDerivAt_active_zero {q t y : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hcritical : deriv (Theta.squaredValue q t) y = 0) :
    HasDerivAt (fun x => Complex.normSq (baseProfile ((q:ℂ)*Theta.arc t) x)) 0
      (Real.arccos (Real.sqrt y)) := by
  let a := Real.arccos (Real.sqrt y)
  have hf := (Theta.differentiableAt_squaredValue_y q t y hq hq1).hasDerivAt
  rw [hcritical] at hf
  have hf' : HasDerivAt (Theta.squaredValue q t) 0 (Real.cos a^2) := by
    simpa [a,cos_sq_active hy] using hf
  have h := hf'.comp a ((Real.hasDerivAt_cos a).pow 2)
  have heq : (fun x => Complex.normSq (baseProfile ((q:ℂ)*Theta.arc t) x)) =
      (Theta.squaredValue q t) ∘ (fun x : ℝ => Real.cos x^2) := by
    funext x
    exact normSq_baseProfile q t x
  rw [heq]
  simpa [a] using! h

/-- The actual base value and its derivative are perpendicular at the
interior active angle, as required by the nonlinear test. -/
theorem active_pairing_zero {q t y : ℝ} (hbox : Target.parameterBox q t y)
    (hcritical : Target.criticalEquations q t y) :
    MeanTest.pairing (baseProfile ((q:ℂ)*Theta.arc t) (Real.arccos (Real.sqrt y)))
      (RawSpectral.full .Hp ((q:ℂ)*Theta.arc t) 1 y) = 0 := by
  obtain ⟨hq,ht,hy⟩ := hbox
  have hq0 : 0 < q := by linarith [hq.1]
  have hq1 : q < 1 := by linarith [hq.2]
  have hy01 : y ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have h := Theta.hasDerivAt_normSq_real
    (baseProfile_hasDerivAt_active (RawSpectral.norm_curvature_le (t:=t) hq) hy01)
  have hz := normSq_hasDerivAt_active_zero hq0 hq1 hy01 hcritical.1
  have he := h.unique hz
  simpa [MeanTest.pairing,mul_comm] using he

theorem active_derivative_norm_bound {q t y : ℝ} (hbox : Target.parameterBox q t y) :
    ‖RawSpectral.full .Hp ((q:ℂ)*Theta.arc t) 1 y‖ ≤ (6/5:ℝ) :=
  (Certificates.SpectralWeight.actual_weight_and_derivative_bounds q t y
    hbox.1 hbox.2.1 hbox.2.2).2.2.2.2.le

end
end Erdos513.ActiveAngles
