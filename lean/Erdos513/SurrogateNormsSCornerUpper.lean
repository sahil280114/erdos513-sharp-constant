import Erdos513.SurrogateNormsSCornerData

namespace Erdos513.SurrogateSCorner
open SurrogateSamples SurrogateNorms SurrogateCoefficientMean SurrogateParameter
open scoped BigOperators
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem upper_checked_0 : upper 0=upperLiteral 0 := by decide +kernel
theorem upper_checked_1 : upper 1=upperLiteral 1 := by decide +kernel
theorem upper_checked_2 : upper 2=upperLiteral 2 := by decide +kernel

end Erdos513.SurrogateSCorner
