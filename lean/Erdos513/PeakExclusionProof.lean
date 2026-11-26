/- Section 9 (Theorem `thm:peak`): the middle gap of three consecutive double
transitions is not a strict local maximum. Assembled from the nine covered
tables of Table S (every comparison, prune and reflection box and every node
of the partition trees is kernel-checked), the Section 9.2 classification, the
bootstrap and the per-model exclusions. Exactly three analytic statements are
still hypotheses: the two cyclic estimates of Section 8.1 (relation-free all
pairs, two edges) and the weighted tail bound of Section 9.1.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Theorem `thm:peak`. Reused Lean foundations: Tejasvi
Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakExclusionAssembly
import Erdos513.PeakCoverEight
import Erdos513.PeakCoverNine
import Erdos513.ResidueClassGap
import Erdos513.Certificates.SurrogateSCover_coincident4

namespace Erdos513
open PeakCover

/-- `PeakExclusion` from the two Section 8.1 cyclic estimates (they enter only
through the classification), the cover of the ninth table and the ambient
bounds of the ninth model. The eight integer tables and the classification are
proved. -/
theorem peakExclusion_of_estimates_and_ninth
    (hrf : CyclicPeakEstimates.RelationFreeEstimate) (hte : CyclicPeakEstimates.TwoEdgeEstimate)
    (h9 : ∀ x,nineBox.Contains x → Excluded9 x) (hamb : NineAmbient) : PeakExclusion :=
  peakExclusion_of_covers
    (fun _ _ _ _ hd hdE hD hDE hne =>
      ResidueClassGap.gap_classification_exists hrf hte hd hdE hD hDE hne)
    cover_three cover_two h9 hamb

/-- The parameter of the ninth cover: the weighted two-point exclusion for
every peak configuration of the ninth class. -/
theorem nineWeighted (hW : PeakWeighted.WeightedTailBound) :
    Certificates.SurrogateSCover.coincident4.Weighted := by
  intro f hf K hP hC
  exact weightedExclusion hW hf K hP hC

/-- The ninth table is covered. -/
theorem cover_nine (hW : PeakWeighted.WeightedTailBound) :
    ∀ x,nineBox.Contains x → Excluded9 x :=
  Certificates.SurrogateSCover.coincident4.cover (nineWeighted hW)

/-- **Section 9, Theorem `thm:peak`**, from exactly three analytic statements:
the relation-free all-pairs estimate and the two-edge estimate of Section 8.1,
and the weighted tail bound `eq:weighted` of Section 9.1. -/
theorem peakExclusion_of (hrf : CyclicPeakEstimates.RelationFreeEstimate)
    (hte : CyclicPeakEstimates.TwoEdgeEstimate) (hW : PeakWeighted.WeightedTailBound) :
    PeakExclusion :=
  peakExclusion_of_estimates_and_ninth hrf hte (cover_nine hW) (nineAmbient hW)

end Erdos513
