import Erdos513.Certificates.SurrogateRoots512Data

namespace Erdos513.Certificates.SurrogateRoots512
open SurrogateSamples IntervalKernel IntervalKernel.Annotated
set_option maxRecDepth 400000
set_option maxHeartbeats 0
theorem checked20 : ∀ j : Fin 16, gridRoot 40 48 ((320+j.val:ℕ):ZMod 512)=points ((320+j.val:ℕ):ZMod 512) := by decide +kernel
theorem error20 : ∀ j : Fin 16, gridRootError 40 48 ((320+j.val:ℕ):ZMod 512)≤(1/(2:ℚ)^37) := by decide +kernel
end Erdos513.Certificates.SurrogateRoots512
