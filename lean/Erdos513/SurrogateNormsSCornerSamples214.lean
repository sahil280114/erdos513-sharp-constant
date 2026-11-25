import Erdos513.SurrogateNormsSCornerData

namespace Erdos513.SurrogateSCorner
open SurrogateSamples SurrogateNorms SurrogateCoefficientMean SurrogateParameter
open scoped BigOperators
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem samples_equal_214 : ∀ t : Fin 16,
    sampleFromRoots (c 2) roots ((224+t.val:ℕ):ZMod 256)=samplePoints 2 ((224+t.val:ℕ):ZMod 256) := by decide +kernel
theorem samples_checked_214 : ∀ t : Fin 16,
    let j : ZMod 256 := ((224+t.val:ℕ):ZMod 256)
    graphCheck kernelQ (21/125) (samplePoints 2 j)
      (witnesses 2 j).1 (witnesses 2 j).2.1 (witnesses 2 j).2.2=true := by decide +kernel

end Erdos513.SurrogateSCorner
