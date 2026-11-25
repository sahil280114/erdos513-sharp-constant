/-
The actual entire-function consequences of a genuine critical theta triple.
The angular cap is discharged by the checked sign certificates; existence of
the triple is supplied separately by validated root computation.
Source mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance.
-/
import Erdos513.ThetaAngularShapeActual
import Erdos513.ThetaCriticalBounds
import Erdos513.ThetaLimit
import Erdos513.ThetaPairing

namespace Erdos513.ThetaCriticalAttainer

open Filter

theorem bilateralNorm_eq_activeNorm {q t y : ℝ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y) :
    Theta.bilateralNorm q t = Theta.activeNorm q t := by
  have hq0 : 0 < q := by linarith [hbox.1.1]
  have hq1 : q < 1 := by linarith [hbox.1.2]
  exact Theta.bilateralNorm_eq_activeNorm_of_le q t hq0 hq1
    (ThetaAngularShape.actual_angularMaximumAtOne hbox hcritical)

theorem lowerRatio_eq_inv_activeNorm {q t y : ℝ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y) :
    Analytic.lowerRatio (Theta.entire q t) = (Theta.activeNorm q t)⁻¹ := by
  have hq0 : 0 < q := by linarith [hbox.1.1]
  have hq1 : q < 1 := by linarith [hbox.1.2]
  rw [Theta.lowerRatio_entire q t hq0 hq1,bilateralNorm_eq_activeNorm hbox hcritical]

/-- The exact limit inferior is stated in the original maximum-term notation. -/
theorem liminf_ratio_eq_inv_activeNorm {q t y : ℝ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y) :
    liminf (fun r : ℝ =>
      Mt51a.maxTerm (Theta.entire q t) r/Mt51a.maxModulus (Theta.entire q t) r)
      atTop = (Theta.activeNorm q t)⁻¹ :=
  lowerRatio_eq_inv_activeNorm hbox hcritical

theorem entire_isTranscendental {q t y : ℝ} (hbox : Target.parameterBox q t y) :
    Mt51a.IsTranscendentalEntire (Theta.entire q t) := by
  exact Theta.isTranscendentalEntire_entire q t (by linarith [hbox.1.1]) (by linarith [hbox.1.2])

theorem inv_activeNorm_le_B {q t y : ℝ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y) :
    (Theta.activeNorm q t)⁻¹ ≤ Mt51a.B := by
  rw [← lowerRatio_eq_inv_activeNorm hbox hcritical]
  exact Analytic.lowerRatio_le_B (entire_isTranscendental hbox)

/-- All entire-function and numerical upper conclusions already follow from
any actual critical triple in the source box. Global optimality and the lower
numerical enclosure are deliberately absent from this conditional bundle. -/
theorem critical_entire_consequences {q t y : ℝ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y) :
    Theta.activeNorm q t < (170917143/100000000:ℝ) ∧
    Mt51a.IsTranscendentalEntire (Theta.entire q t) ∧
    (Theta.activeNorm q t)⁻¹ ≤ Mt51a.B ∧
    liminf (fun r : ℝ =>
      Mt51a.maxTerm (Theta.entire q t) r/Mt51a.maxModulus (Theta.entire q t) r)
      atTop = (Theta.activeNorm q t)⁻¹ :=
  ⟨ThetaCriticalBounds.activeNorm_lt_rational hbox hcritical,
    entire_isTranscendental hbox,inv_activeNorm_le_B hbox hcritical,
    liminf_ratio_eq_inv_activeNorm hbox hcritical⟩

end Erdos513.ThetaCriticalAttainer
