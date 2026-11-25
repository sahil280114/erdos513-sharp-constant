/-
The periodic quadratic comparison with both amplitude and radius side
conditions discharged. Based on Section12 of Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1. New formalization prepared with AI assistance.
-/
import Erdos513.PeriodicMeanComparison
import Erdos513.UniformBaseCap

namespace Erdos513.PeriodicTestBounds

open CurvatureMeanTest PeriodicMeanComparison ProductAverages

variable {L : ℕ} [NeZero L]

theorem perturbed_norm_le_radius {q t : ℝ} {v : ZMod L → ℂ}
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon) (i : ZMod L) :
    ‖(q:ℂ)*Theta.arc t+v i‖ ≤ SpectralTail.radius := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hw : ‖(q:ℂ)*Theta.arc t‖ = q := by
    simp only [norm_mul,Theta.norm_arc,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hq0,mul_one]
  have h := norm_add_le ((q:ℂ)*Theta.arc t) (v i)
  rw [hw] at h
  have hi := hv i
  unfold ScalarComparison.epsilon at hi
  unfold SpectralTail.radius
  linarith [hq.2]

/-- The exact weighted error-budget upper bound for actual periodic profiles.
All amplitude and radius side conditions follow from the source parameter box. -/
theorem actual_weighted_quadratic_le_budget {q t y : ℝ} {v : ZMod L → ℂ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hcap : ∀ x k, profileValue ((q:ℂ)*Theta.arc t) v x k ≤ (Theta.activeNorm q t)^2) :
    let w := (q:ℂ)*Theta.arc t
    let weight := Certificates.SpectralWeight.activeWeight w y
    weightedQuadraticMean w v y weight ≤ weightedError weight*(rms v)^2 :=
  PeriodicMeanComparison.actual_weighted_quadratic_le_budget hbox hcritical
    (perturbed_norm_le_radius hbox.1 hv) hv
    (fun x => (UniformBaseCap.actual_base_amplitude_bound hbox.1 hbox.2.1 x).le) hcap

theorem actual_weighted_quadratic_le_margin {q t y : ℝ} {v : ZMod L → ℂ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hcap : ∀ x k, profileValue ((q:ℂ)*Theta.arc t) v x k ≤ (Theta.activeNorm q t)^2) :
    weightedQuadraticMean ((q:ℂ)*Theta.arc t) v y
      (Certificates.SpectralWeight.activeWeight ((q:ℂ)*Theta.arc t) y) ≤
      (975279/1000000:ℝ)*(rms v)^2 :=
  PeriodicMeanComparison.actual_weighted_quadratic_le_margin hbox hcritical
    (perturbed_norm_le_radius hbox.1 hv) hv
    (fun x => (UniformBaseCap.actual_base_amplitude_bound hbox.1 hbox.2.1 x).le) hcap

theorem actual_weighted_quadratic_le_rms_sq {q t y : ℝ} {v : ZMod L → ℂ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hcap : ∀ x k, profileValue ((q:ℂ)*Theta.arc t) v x k ≤ (Theta.activeNorm q t)^2) :
    weightedQuadraticMean ((q:ℂ)*Theta.arc t) v y
      (Certificates.SpectralWeight.activeWeight ((q:ℂ)*Theta.arc t) y) ≤ (rms v)^2 :=
  PeriodicMeanComparison.actual_weighted_quadratic_le_rms_sq hbox hcritical
    (perturbed_norm_le_radius hbox.1 hv) hv
    (fun x => (UniformBaseCap.actual_base_amplitude_bound hbox.1 hbox.2.1 x).le) hcap

/-- Version with the actual complex-profile norm cap used in the periodic
comparison, without a separate squared-value premise. -/
theorem actual_weighted_quadratic_le_rms_sq_of_norm_cap {q t y : ℝ} {v : ZMod L → ℂ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hv : ∀ i, ‖v i‖ ≤ ScalarComparison.epsilon)
    (hcap : ∀ x k, ‖fullProfile ((q:ℂ)*Theta.arc t) v x k‖ ≤ Theta.activeNorm q t) :
    weightedQuadraticMean ((q:ℂ)*Theta.arc t) v y
      (Certificates.SpectralWeight.activeWeight ((q:ℂ)*Theta.arc t) y) ≤ (rms v)^2 := by
  apply actual_weighted_quadratic_le_rms_sq hbox hcritical hv
  intro x k
  simpa only [profileValue,Complex.normSq_eq_norm_sq] using
    pow_le_pow_left₀ (norm_nonneg _) (hcap x k) 2

end Erdos513.PeriodicTestBounds
