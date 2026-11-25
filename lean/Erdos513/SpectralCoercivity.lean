/-
The actual infinite spectral certificate controls the actual finite Fourier
sum for every positive period. Based on Section12 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance.
-/
import Erdos513.Certificates.SpectralInfinite
import Erdos513.Certificates.SpectralWeightInfinite
import Erdos513.CurvatureFourier
import Erdos513.Target

namespace Erdos513.SpectralCoercivity

open SpectralFormulas CyclicFourier
open scoped BigOperators

noncomputable section

def complexValue (m : SymmetricForm) (u v : ℂ) : ℝ :=
  hermitianQuadratic m.a m.b m.c u v

theorem complexValue_add (m n : SymmetricForm) (u v : ℂ) :
    complexValue (m.add n) u v = complexValue m u v+complexValue n u v := by
  unfold complexValue hermitianQuadratic SymmetricForm.add
  dsimp only
  ring

theorem complexValue_scale (m : SymmetricForm) (s : ℝ) (u v : ℂ) :
    complexValue (m.scale s) u v = s*complexValue m u v := by
  unfold complexValue hermitianQuadratic SymmetricForm.scale
  dsimp only
  ring

def combinedForm (w : ℂ) (X y weight : ℝ) : SymmetricForm :=
  ((zeroForm X (Certificates.Spectral.fullRaw w X 1)).scale weight).add
    ((interiorForm X (Certificates.Spectral.fullRaw w X y)).scale (1-weight))

theorem excess_eq (w : ℂ) (X y weight a b : ℝ) :
    (excessForm X weight (Certificates.Spectral.fullRaw w X 1)
      (Certificates.Spectral.fullRaw w X y)).value a b =
      (combinedForm w X y weight).value a b-(4/3)*(a^2+b^2) := by
  unfold excessForm combinedForm SymmetricForm.value
  dsimp only
  ring

theorem actual_combinedForm_lower {q t y : ℝ}
    (hbox : Target.parameterBox q t y) {X weight : ℝ}
    (hX : X ∈ Set.Icc (-1:ℝ) 1) (hw : weight ∈ Set.Icc (7/25:ℝ) (3/10:ℝ))
    (a b : ℝ) :
    (4/3)*(a^2+b^2) ≤ (combinedForm ((q:ℂ)*Theta.arc t) X y weight).value a b := by
  by_cases hab : a ≠ 0 ∨ b ≠ 0
  · have h := Certificates.Spectral.actual_spectral_matrix_positive q t X y weight
      hbox.1 hbox.2.1 hX hbox.2.2 hw a b hab
    rw [excess_eq] at h
    linarith
  · push Not at hab
    simp [hab.1,hab.2,SymmetricForm.value]

theorem actual_complexValue_lower {q t y : ℝ}
    (hbox : Target.parameterBox q t y) {X weight : ℝ}
    (hX : X ∈ Set.Icc (-1:ℝ) 1) (hw : weight ∈ Set.Icc (7/25:ℝ) (3/10:ℝ))
    (u v : ℂ) :
    (4/3)*(Complex.normSq u+Complex.normSq v) ≤
      complexValue (combinedForm ((q:ℂ)*Theta.arc t) X y weight) u v := by
  apply hermitianQuadratic_lower
  exact actual_combinedForm_lower hbox hX hw

variable {N : ℕ} [NeZero N]

def fourierEnergy (w : ℂ) (y weight : ℝ) (v : ZMod N → ℂ) : ℝ :=
  ∑ ω, complexValue (combinedForm w (ZMod.stdAddChar ω).re y weight)
    (coefficient (fun k => ((v k).re:ℂ)) ω) (coefficient (fun k => ((v k).im:ℂ)) ω)

/-- The `(4/3)I` bound applies to the actual Fourier coefficients and actual
spatial mean-square deviation, without an assumption about a spectral model. -/
theorem actual_fourierEnergy_lower {q t y : ℝ}
    (hbox : Target.parameterBox q t y) {weight : ℝ}
    (hw : weight ∈ Set.Icc (7/25:ℝ) (3/10:ℝ)) (v : ZMod N → ℂ) :
    (4/3)*ProductAverages.rms v^2 ≤ fourierEnergy ((q:ℂ)*Theta.arc t) y weight v := by
  have h := spectral_quadratic_lower (fun k => (v k).re) (fun k => (v k).im)
    (fun ω => (combinedForm ((q:ℂ)*Theta.arc t) (ZMod.stdAddChar ω).re y weight).a)
    (fun ω => (combinedForm ((q:ℂ)*Theta.arc t) (ZMod.stdAddChar ω).re y weight).b)
    (fun ω => (combinedForm ((q:ℂ)*Theta.arc t) (ZMod.stdAddChar ω).re y weight).c)
    (4/3) (fun ω => actual_combinedForm_lower hbox (frequencyCoordinate_mem ω) hw)
  rw [rms_sq_eq_realMean_normSq]
  simpa only [fourierEnergy,complexValue,Complex.normSq_apply,pow_two] using h

theorem active_fourierEnergy_lower {q t y : ℝ}
    (hbox : Target.parameterBox q t y) (v : ZMod N → ℂ) :
    (4/3)*ProductAverages.rms v^2 ≤
      fourierEnergy ((q:ℂ)*Theta.arc t) y
        (Certificates.SpectralWeight.activeWeight ((q:ℂ)*Theta.arc t) y) v := by
  have hw := Certificates.SpectralWeight.activeWeight_mem q t y hbox.1 hbox.2.1 hbox.2.2
  exact actual_fourierEnergy_lower hbox ⟨hw.1.le,hw.2.le⟩ v

theorem fourierEnergy_weighted (w : ℂ) (y weight : ℝ) (v : ZMod N → ℂ) :
    fourierEnergy w y weight v =
      weight*(∑ ω, complexValue (zeroForm (ZMod.stdAddChar ω).re
        (Certificates.Spectral.fullRaw w (ZMod.stdAddChar ω).re 1))
        (coefficient (fun k => ((v k).re:ℂ)) ω) (coefficient (fun k => ((v k).im:ℂ)) ω))+
      (1-weight)*(∑ ω, complexValue (interiorForm (ZMod.stdAddChar ω).re
        (Certificates.Spectral.fullRaw w (ZMod.stdAddChar ω).re y))
        (coefficient (fun k => ((v k).re:ℂ)) ω) (coefficient (fun k => ((v k).im:ℂ)) ω)) := by
  simp only [fourierEnergy,combinedForm,complexValue_add,complexValue_scale,
    Finset.sum_add_distrib,Finset.mul_sum]

end
end Erdos513.SpectralCoercivity
