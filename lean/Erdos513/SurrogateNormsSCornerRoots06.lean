import Erdos513.SurrogateNormsSCornerData

namespace Erdos513.SurrogateSCorner
open SurrogateSamples SurrogateNorms SurrogateCoefficientMean SurrogateParameter
open scoped BigOperators
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem roots_checked_06 : ∀ t : Fin 16,
    gridRoot 30 48 ((96+t.val:ℕ):ZMod 256)=roots ((96+t.val:ℕ):ZMod 256) := by decide +kernel
theorem errors_checked_06 : ∀ t : Fin 16,
    gridRootError 30 48 ((96+t.val:ℕ):ZMod 256) ≤ rootError := by decide +kernel

end Erdos513.SurrogateSCorner
