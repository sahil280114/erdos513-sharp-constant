/- Endpoint inspection for the weighted tail bound of Section 9.1 and its
corollaries, now free of the hypothesis `WeightedTailBound`.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Sections 9.1 and 9.3.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.PeakWeightedFinal
import Erdos513.PeakWeightedBootstrap

namespace Erdos513.PeakWeighted
noncomputable section

variable {f : ℂ → ℂ}

/-- Bootstrap (tex 499-508), hypothesis-free: in the coincident case under a
cap below `C₀`, `u>1/46` and `v>1/46`. -/
theorem bootstrap_holds (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hsum : K.gap 0+K.gap 2=K.gap 1) {C : ℝ} (hC : C<85459/50000) (hcap : K.Capped C) :
    K.gap 1<46*K.gap 0 ∧ K.gap 1<46*K.gap 2 :=
  bootstrap weightedTailBound hf K hsum hC hcap

/-- Weighted boxes of Table S (tex 531), hypothesis-free. -/
theorem weighted_box_exclusion_holds (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hsum : K.gap 0+K.gap 2=K.gap 1) {C : ℝ} (hC : C≤171/100) (hcap : K.Capped C)
    (hu : 100*K.gap 0≤8*K.gap 1) :
    ¬(PeakRadial.y K≤(72/100)^8 ∧ PeakRadial.β K≤(87/100)^8) :=
  weighted_box_exclusion weightedTailBound hf K hsum hC hcap hu

end
end Erdos513.PeakWeighted

#check @Erdos513.PeakWeighted.weightedTailBound
#check @Erdos513.PeakWeighted.profileTailBound
#print axioms Erdos513.PeakWeighted.weightedTailBound
#print axioms Erdos513.PeakWeighted.bootstrap_holds
#print axioms Erdos513.PeakWeighted.weighted_box_exclusion_holds
