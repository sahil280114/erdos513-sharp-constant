/-
The complete local periodic-profile comparison in Section12 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.

All product, derivative, Fourier, spectral-certificate and error estimates
are discharged. The theta parameter box and exact critical equations remain
explicit; existence of their solution and localization of arbitrary entire
functions are separate obligations for the full sharp target.
-/
import Erdos513.CurvatureSpectralIdentity
import Erdos513.PeriodicTestBounds
import Erdos513.PeriodicRigidity
import Erdos513.PeriodicCyclicClosing
import Erdos513.ThetaParameterInjectivity

namespace Erdos513.PeriodicComparison

open CurvatureMeanTest ProductAverages

section Cyclic

variable {N : ℕ} [NeZero N]

theorem actual_energy_upper_of_norm_cap {q t y : ℝ} {v : ZMod N → ℂ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hv : ∀ k, ‖v k‖ ≤ ScalarComparison.epsilon)
    (hcap : ∀ x k, ‖fullProfile ((q:ℂ)*Theta.arc t) v x k‖ ≤ Theta.activeNorm q t) :
    SpectralCoercivity.fourierEnergy ((q:ℂ)*Theta.arc t) y
      (Certificates.SpectralWeight.activeWeight ((q:ℂ)*Theta.arc t) y) v ≤ rms v^2 := by
  have hy : y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [hbox.2.2.1],by linarith [hbox.2.2.2]⟩
  rw [← CyclicFourier.weightedQuadraticMean_eq_fourierEnergy
    CurvatureMeanTest.epsilon_nonneg (RawSpectral.norm_curvature_le (t:=t) hbox.1)
    (PeriodicTestBounds.perturbed_norm_le_radius hbox.1 hv) hv hy]
  exact PeriodicTestBounds.actual_weighted_quadratic_le_rms_sq_of_norm_cap hbox hcritical hv hcap

/-- Rigidity of the actual periodic profile cap: under the exact theta
critical equations every permitted deviation vanishes. -/
theorem deviations_zero_of_profile_cap {q t y : ℝ} {v : ZMod N → ℂ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hv : ∀ k, ‖v k‖ ≤ ScalarComparison.epsilon)
    (hcap : ∀ x k, ‖fullProfile ((q:ℂ)*Theta.arc t) v x k‖ ≤ Theta.activeNorm q t) :
    ∀ k, v k=0 :=
  PeriodicRigidity.deviations_zero_of_energy_upper hbox
    (actual_energy_upper_of_norm_cap hbox hcritical hv hcap)

/-- The local periodic conclusion of Section12, for the actual infinite
profiles and every positive period. No Fourier or remainder premise remains. -/
theorem exists_profile_norm_ge {q t y : ℝ} {v : ZMod N → ℂ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hv : ∀ k, ‖v k‖ ≤ ScalarComparison.epsilon) :
    ∃ k : ZMod N, ∃ x : ℝ,
      Theta.activeNorm q t ≤ ‖fullProfile ((q:ℂ)*Theta.arc t) v x k‖ := by
  by_contra hn
  push_neg at hn
  have hcap : ∀ x k, ‖fullProfile ((q:ℂ)*Theta.arc t) v x k‖ ≤ Theta.activeNorm q t :=
    fun x k => (hn k x).le
  have he := PeriodicRigidity.norm_zero_angle_of_energy_upper hbox
    (actual_energy_upper_of_norm_cap hbox hcritical hv hcap) (0:ZMod N)
  exact (ne_of_lt (hn 0 0)) he

end Cyclic

/-- Every already localized bilateral profile cap is at least the active
theta value. The exact compact periodic-closing theorem discharges the
passage from a bilateral sequence to a finite cyclic sequence. -/
theorem localized_bilateral_cap_ge {q t y C : ℝ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (u : CurvatureProfiles.Curvatures)
    (hu : ∀ j, ‖u j-LocalizationGeometry.center‖ ≤ (1/40:ℝ))
    (hcap : ∀ k x, ‖CurvatureProfiles.profile u k x‖ ≤ C) :
    Theta.activeNorm q t ≤ C := by
  by_contra hn
  have hCA : C < Theta.activeNorm q t := lt_of_not_ge hn
  obtain ⟨N,hN,v,_,hv,hstrict⟩ := PeriodicCyclicClosing.exists_cyclic_deviation_cap
    hbox.1 hbox.2.1 u hu hCA hcap
  letI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨k,x,hge⟩ := exists_profile_norm_ge hbox hcritical hv
  exact (not_lt_of_ge hge) (hstrict k x)

/-- In particular, no distinct nearby constant curvature can have every
actual profile value below the active value of a critical base curvature. -/
theorem constant_curvature_rigidity {q t y : ℝ} {z : ℂ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hz : ‖z-(q:ℂ)*Theta.arc t‖ ≤ ScalarComparison.epsilon)
    (hcap : ∀ x, ‖baseProfile z x‖ ≤ Theta.activeNorm q t) :
    z=(q:ℂ)*Theta.arc t := by
  let v : ZMod 1 → ℂ := fun _ => z-(q:ℂ)*Theta.arc t
  have hv : ∀ k, ‖v k‖ ≤ ScalarComparison.epsilon := fun _ => hz
  have hc : ∀ x k, ‖fullProfile ((q:ℂ)*Theta.arc t) v x k‖ ≤ Theta.activeNorm q t := by
    intro x k
    simpa [fullProfile,v,constant_cyclicProfile] using hcap x
  have he := deviations_zero_of_profile_cap hbox hcritical hv hc (0:ZMod 1)
  exact sub_eq_zero.mp he

end Erdos513.PeriodicComparison
