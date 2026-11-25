import Erdos513.SurrogateNormsSCornerData

namespace Erdos513.SurrogateSCorner
open SurrogateSamples SurrogateNorms SurrogateCoefficientMean SurrogateParameter
open scoped BigOperators
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem coefficient_transport_checked : ∀ k i a, coefficients k i a=transported k i a := by decide +kernel
theorem numerator_transport_checked : numerator=transportedNumerator := by decide +kernel
theorem phase_checked : gridPhaseCheck 48 256=true := by decide +kernel
theorem moments_checked : ∀ k : Fin 3, 0 ≤ momentRoots k ∧
    rationalMoment (c k) (shifts k) ≤ (momentRoots k)^2 := by decide +kernel
theorem literal_margin_checked : (1/20:ℚ) < numerator-(171/100:ℚ)*∑ k, upperLiteral k := by decide +kernel

end Erdos513.SurrogateSCorner
