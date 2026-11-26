/- The sharp maximum-term theorem from the two analytic statements still open
at midday on 26 November 2026: the two-edge estimate of Section 8.1 and the
profile form of the weighted tail bound of Section 9.1. The relation-free
estimate is `CyclicRelationFree.relationFreeEstimate`; the passage from the
profile bound to the knot bound is `PeakWeighted.weightedTailBound_of_profile`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.PeakExclusionFinal
import Erdos513.CyclicRelationFree
import Erdos513.PeakWeightedKnot

namespace Erdos513

/-- Section 9, conditional on exactly two named statements. -/
theorem peakExclusion_of_two (hte : CyclicPeakEstimates.TwoEdgeEstimate)
    (hP : PeakWeighted.ProfileTailBound) : PeakExclusion :=
  peakExclusion_of CyclicRelationFree.relationFreeEstimate hte
    (PeakWeighted.weightedTailBound_of_profile hP)

/-- The complete target, conditional on exactly two named statements. -/
theorem sharp_of_two (hte : CyclicPeakEstimates.TwoEdgeEstimate)
    (hP : PeakWeighted.ProfileTailBound) : Target.SharpMaximumTermTheorem :=
  FinalAssembly.sharp_of_peakExclusion (peakExclusion_of_two hte hP)

end Erdos513
