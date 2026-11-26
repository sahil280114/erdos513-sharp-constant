/- The sharp maximum-term theorem from the three analytic statements that the
Section 9 exclusion still assumes. Sections 7 and 10 and the reversed
rise--flat exclusion are proved (`FinalAssemblyDrop`); Section 9 is
`peakExclusion_of`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.FinalAssemblyDrop
import Erdos513.PeakExclusionProof

namespace Erdos513

/-- The complete target, conditional on exactly: the relation-free all-pairs
estimate and the two-edge estimate of Section 8.1, and the weighted tail bound
of Section 9.1. -/
theorem sharp_of_three (hrf : CyclicPeakEstimates.RelationFreeEstimate)
    (hte : CyclicPeakEstimates.TwoEdgeEstimate) (hW : PeakWeighted.WeightedTailBound) :
    Target.SharpMaximumTermTheorem :=
  FinalAssembly.sharp_of_peakExclusion (peakExclusion_of hrf hte hW)

end Erdos513
