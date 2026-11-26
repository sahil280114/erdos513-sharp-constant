/- Theorem 1.1, the sharp maximum-term theorem, with no hypotheses.
Section 9 is `peakExclusion_of` applied to the relation-free and two-edge
estimates of Section 8.1 and the weighted tail bound of Section 9.1; Sections 7
and 10 enter through `FinalAssembly.sharp_of_peakExclusion`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.PeakExclusionReduced
import Erdos513.CyclicTwoEdge
import Erdos513.PeakWeightedFinal

namespace Erdos513

/-- Section 9: three tied local knots never form a strict peak of gaps. -/
theorem peakExclusion : PeakExclusion :=
  peakExclusion_of CyclicRelationFree.relationFreeEstimate CyclicTwoEdge.twoEdgeEstimate
    PeakWeighted.weightedTailBound

/-- Theorem 1.1: the sharp value of the Erdős maximum-term constant, uniqueness
of the critical parameters, and attainment. -/
theorem sharpMaximumTermTheorem : Target.SharpMaximumTermTheorem :=
  FinalAssembly.sharp_of_peakExclusion peakExclusion

end Erdos513
