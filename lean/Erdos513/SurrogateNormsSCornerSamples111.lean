import Erdos513.SurrogateNormsSCornerData

namespace Erdos513.SurrogateSCorner
open SurrogateSamples SurrogateNorms SurrogateCoefficientMean SurrogateParameter
open scoped BigOperators
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem samples_equal_111 : ∀ t : Fin 16,
    sampleFromRoots (c 1) roots ((176+t.val:ℕ):ZMod 256)=samplePoints 1 ((176+t.val:ℕ):ZMod 256) := by decide +kernel
theorem samples_checked_111 : ∀ t : Fin 16,
    let j : ZMod 256 := ((176+t.val:ℕ):ZMod 256)
    graphCheck kernelQ (21/125) (samplePoints 1 j)
      (witnesses 1 j).1 (witnesses 1 j).2.1 (witnesses 1 j).2.2=true := by decide +kernel

end Erdos513.SurrogateSCorner
