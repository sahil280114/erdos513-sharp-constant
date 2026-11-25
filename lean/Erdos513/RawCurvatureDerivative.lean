/-
The real curvature derivatives used to define the active-angle weight in
Section12 of Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
The derivative is taken for the actual infinite profile, not its truncation.
-/
import Erdos513.RawSpectralAnalytic
import Erdos513.ThetaDerivatives

namespace Erdos513.RawCurvatureDerivative

open scoped BigOperators

noncomputable section

theorem pCoeff_at_one (n : ℕ) : SpectralPolynomials.pCoeff n 1 = (Theta.triangular n:ℝ) := by
  simp only [SpectralPolynomials.pCoeff,SpectralPolynomials.frequencyCos_at_one,mul_one]
  exact_mod_cast CurvatureProfiles.sum_weights n

theorem full_H_eq_curvatureSeries (w : ℂ) (X y : ℝ) :
    RawSpectral.full .H w X y = ((2*Real.sqrt y:ℝ):ℂ)*Theta.curvatureSeries w y := by
  rw [Theta.curvatureSeries,← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [RawSpectral.term,RawSpectral.degreeLoss,RawSpectral.coefficient,
    Nat.sub_zero,SpectralPolynomials.cosTerm]
  push_cast
  ring

theorem full_U_eq_curvature_deriv {w : ℂ} (hw : ‖w‖ < 1) (y : ℝ) :
    RawSpectral.full .U w 1 y =
      ((2*Real.sqrt y:ℝ):ℂ)*deriv (fun z => Theta.curvatureSeries z y) w := by
  have h := (Theta.hasSum_deriv_curvatureSeries hw y).mul_left ((2*Real.sqrt y:ℝ):ℂ)
  rw [← h.tsum_eq]
  apply tsum_congr
  intro n
  simp only [RawSpectral.term,RawSpectral.degreeLoss,RawSpectral.coefficient,
    SpectralPolynomials.cosTerm,pCoeff_at_one]
  push_cast
  ring

theorem full_H_hasDerivAt_curvature {w : ℂ} (hw : ‖w‖ < 1) (X y : ℝ) :
    HasDerivAt (fun z : ℂ => RawSpectral.full .H z X y) (RawSpectral.full .U w 1 y) w := by
  simp_rw [full_H_eq_curvatureSeries]
  rw [full_U_eq_curvature_deriv hw y]
  exact (Theta.analyticAt_curvatureSeries hw y).differentiableAt.hasDerivAt.const_mul _

/-- A real displacement of the curvature has the same complex first variation. -/
theorem real_displacement_hasDerivAt {w : ℂ} (hw : ‖w‖ < 1) (X y : ℝ) :
    HasDerivAt (fun a : ℝ => RawSpectral.full .H (w+(a:ℂ)) X y)
      (RawSpectral.full .U w 1 y) 0 := by
  have ho : HasDerivAt (fun z : ℂ => RawSpectral.full .H z X y)
      (RawSpectral.full .U w 1 y) (w+id (0:ℂ)) := by
    simpa using full_H_hasDerivAt_curvature hw X y
  have h := ho.comp (0:ℂ) ((hasDerivAt_id (0:ℂ)).const_add w)
  simpa using h.comp_ofReal

/-- The exact real curvature derivative `g` used in the weight certificate. -/
theorem squared_norm_real_derivative {w : ℂ} (hw : ‖w‖ < 1) (X y : ℝ) :
    deriv (fun a : ℝ => Complex.normSq (RawSpectral.full .H (w+(a:ℂ)) X y)) 0 =
      2*(star (RawSpectral.full .H w X y)*RawSpectral.full .U w 1 y).re := by
  have h := Theta.hasDerivAt_normSq_real (real_displacement_hasDerivAt hw X y)
  simpa [mul_comm] using h.deriv

end
end Erdos513.RawCurvatureDerivative
