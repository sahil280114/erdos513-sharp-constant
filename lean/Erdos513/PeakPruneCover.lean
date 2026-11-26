/- The prune tests of Table S in the interface of the Section 9 cover
(`PeakCover.excluded3_of_prune`, `excluded2_of_prune`, `excluded9_of_prune`):
an accepted box contains the parameter point of no peak configuration in the
class of the model. The weighted two-point boxes use the weighted tail bound
`PeakWeighted.WeightedTailBound` of stream `w2`, which is a NAMED HYPOTHESIS
there (not proved in this stream either); it is an explicit argument `hW`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 9.3. Reused Lean foundations: Tejasvi Singh Tomar
(Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakPruneTests
import Erdos513.PeakCover
import Erdos513.PeakWeightedBootstrap

namespace Erdos513.PeakPrune
open PeakModelParameters SurrogateSModels PeakCover
noncomputable section

/-- Energy box of a three-component model. -/
theorem three_cover (μ : Three.Model) (lo hi : Fin 2 → ℚ)
    (h : energyTest (Three.ceilingH μ) (Three.ceilingG μ) (lo 0) (lo 1)=true) :
    ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class3 μ K →
      ¬(∀ i,(lo i:ℝ)≤point3 μ K i ∧ point3 μ K i≤(hi i:ℝ)) := by
  intro f hf K hP hC hbox
  exact three_energy μ (lo 0) (hi 0) (lo 1) (hi 1) h hf K hC.ceilH hC.ceilG (hP.capped1 hf)
    ⟨(hbox 0).1,(hbox 0).2,(hbox 1).1,(hbox 1).2⟩

/-- Energy box of a coincident integer model. -/
theorem two_cover (μ : Two.Model) (lo hi : Fin 3 → ℚ)
    (h : energyTest (Two.ceiling μ) (Two.ceilingRight μ) (lo 0) (lo 1)=true) :
    ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class2 μ K →
      ¬(∀ i,(lo i:ℝ)≤pointTwo μ K i ∧ pointTwo μ K i≤(hi i:ℝ)) := by
  intro f hf K hP hC
  have hsum : K.gap 0+K.gap 2=K.gap 1 := hC.1
  have h2 : K.gap 0*Two.height μ=K.gap 1 := hC.2
  have hord : K.gap 0*Two.height μ=Two.ceiling μ*K.gap 1 := by
    have hc : Two.ceiling μ=1 := by cases μ <;> rfl
    rw [hc,one_mul]
    exact h2
  exact two_energy μ lo hi h hf K hord hsum (hP.capped1 hf)

/-- Central-energy box of the ninth model. -/
theorem central_cover (lo hi : Fin 4 → ℚ) (va vb : ℚ) (h : centralTest lo hi va vb=true) :
    ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class9 K →
      ¬(∀ i,(lo i:ℝ)≤PeakModelNine.point K i ∧ PeakModelNine.point K i≤(hi i:ℝ)) := by
  intro f hf K hP hC
  exact central lo hi va vb h hf K hC.1 (hP.capped1 hf)

/-- Radial box of the ninth model. -/
theorem radial_cover (lo hi : Fin 4 → ℚ) (h : radialTest hi=true) :
    ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class9 K →
      ¬(∀ i,(lo i:ℝ)≤PeakModelNine.point K i ∧ PeakModelNine.point K i≤(hi i:ℝ)) := by
  intro f hf K hP hC
  exact radial lo hi h hf K hC.1 (hP.capped1 hf)

/-- Ordinary two-point box of the ninth model. -/
theorem twoPoint_cover (lo hi : Fin 4 → ℚ) (h : twoPointTest hi=true) :
    ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class9 K →
      ¬(∀ i,(lo i:ℝ)≤PeakModelNine.point K i ∧ PeakModelNine.point K i≤(hi i:ℝ)) := by
  intro f hf K hP hC
  exact twoPoint lo hi h hf K hC.1 (hP.capped1 hf)

/-- The per-configuration hypothesis `WeightedExclusion K` follows from the
weighted tail bound of stream `w2` (`PeakWeighted.weighted_box_exclusion`). -/
theorem weightedExclusion_of_tailBound (hW : PeakWeighted.WeightedTailBound) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (K : LocalKnots f) (hsum : K.gap 0+K.gap 2=K.gap 1) {C : ℝ}
    (hC : C≤171/100) (hcap : K.Capped C) : WeightedExclusion K := by
  intro hy hβ hu
  exact PeakWeighted.weighted_box_exclusion hW hf K hsum hC hcap (by omega) ⟨hy,hβ⟩

/-- Weighted two-point box of the ninth model, CONDITIONAL on the named
hypothesis `PeakWeighted.WeightedTailBound`. -/
theorem weighted_cover (hW : PeakWeighted.WeightedTailBound) (lo hi : Fin 4 → ℚ)
    (h : weightedTest hi=true) :
    ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class9 K →
      ¬(∀ i,(lo i:ℝ)≤PeakModelNine.point K i ∧ PeakModelNine.point K i≤(hi i:ℝ)) := by
  intro f hf K hP hC
  exact weighted lo hi h hf K hC.1 (hP.capped1 hf)
    (weightedExclusion_of_tailBound hW hf K hC.1 le_rfl (hP.capped1 hf))

end
end Erdos513.PeakPrune
