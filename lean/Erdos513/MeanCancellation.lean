/-
The actual mean first variation cancels in the weighted three-angle test.
Based on Section12 of Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1. New formalization prepared with AI assistance.
-/
import Erdos513.ActiveAngles
import Erdos513.CurvatureFourier

namespace Erdos513.MeanCancellation

open CyclicFourier CurvatureMeanTest ActiveGradients

variable {N : ℕ} [NeZero N]

theorem realMean_re (v : ZMod N → ℂ) :
    realMean (fun k => (v k).re) = (mean v).re := by
  simp [realMean,mean,Complex.mul_re,← Complex.ofReal_natCast]

theorem realMean_pairing (z : ℂ) (v : ZMod N → ℂ) :
    realMean (fun k => MeanTest.pairing z (v k)) = MeanTest.pairing z (mean v) := by
  have hp (a : ℂ) : MeanTest.pairing z a = ((2:ℂ)*star z*a).re := by
    simp [MeanTest.pairing,Complex.mul_re]
    ring
  simp_rw [hp]
  rw [realMean_re,mean_const_mul]

theorem mean_firstVariation {w : ℂ} {v : ZMod N → ℂ} {e y : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    mean (firstVariation w v (Real.arccos (Real.sqrt y))) =
      RawSpectral.full .U w 1 y*mean v :=
  mean_linearSeries_raw he hw hfull hv hy

theorem mean_firstVariation_neg {w : ℂ} {v : ZMod N → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e) (x : ℝ) :
    mean (firstVariation w v (-x)) = mean (firstVariation w v x) := by
  have h₁ := coefficient_linearSeries he hw hfull hv x (0:ZMod N)
  have h₂ := coefficient_linearSeries he hw hfull hv (-x) (0:ZMod N)
  simp [frequencyAngle,cosineSeries_neg] at h₁ h₂
  exact h₂.trans h₁.symm

theorem mean_linearValue {w : ℂ} {v : ZMod N → ℂ} {e y : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    realMean (linearValue w v (Real.arccos (Real.sqrt y))) =
      (complexGradient w y*mean v).re := by
  unfold linearValue
  rw [realMean_pairing,mean_firstVariation he hw hfull hv hy,
    ActiveAngles.baseProfile_eq_raw w hy]
  simp only [MeanTest.pairing]
  rw [show complexGradient w y*mean v =
    (2:ℂ)*(star (RawSpectral.full .H w 1 y)*(RawSpectral.full .U w 1 y*mean v)) by
      unfold complexGradient; ring]
  simp

theorem mean_linearValue_neg {w : ℂ} {v : ZMod N → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e) (x : ℝ) :
    realMean (linearValue w v (-x)) = realMean (linearValue w v x) := by
  unfold linearValue
  rw [realMean_pairing,realMean_pairing,
    ActiveAngles.baseProfile_even,mean_firstVariation_neg he hw hfull hv]

/-- No residual first-order term remains in the actual averaged nonlinear
test. This conclusion uses the actual theta critical equations. -/
theorem weighted_mean_linearValue_zero {q t y : ℝ} {v : ZMod N → ℂ} {e : ℝ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (he : 0 ≤ e)
    (hfull : ∀ k, ‖(q:ℂ)*Theta.arc t+v k‖ ≤ SpectralTail.radius)
    (hv : ∀ k, ‖v k‖ ≤ e) :
    let w := (q:ℂ)*Theta.arc t
    let weight := Certificates.SpectralWeight.activeWeight w y
    let a := Real.arccos (Real.sqrt y)
    weight*realMean (linearValue w v 0)+(1-weight)/2*
      (realMean (linearValue w v a)+realMean (linearValue w v (-a))) = 0 := by
  dsimp only
  have hw := RawSpectral.norm_curvature_le (t:=t) hbox.1
  have hy01 : y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [hbox.2.2.1],by linarith [hbox.2.2.2]⟩
  have h₀ := mean_linearValue he hw hfull hv (by norm_num : (1:ℝ)∈Set.Icc 0 1)
  simp only [Real.sqrt_one,Real.arccos_one] at h₀
  rw [mean_linearValue_neg he hw hfull hv,h₀,mean_linearValue he hw hfull hv hy01]
  have h := congrArg (fun z : ℂ => (z*mean v).re)
    (activeWeight_cancels_complexGradient hbox hcritical)
  simp only [add_mul,Complex.add_re,zero_mul,Complex.zero_re] at h
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
    zero_mul,mul_zero,zero_add,add_zero,sub_zero,sub_self] at h ⊢
  linarith only [h]

end Erdos513.MeanCancellation
