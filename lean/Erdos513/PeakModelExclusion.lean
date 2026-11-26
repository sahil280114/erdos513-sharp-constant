/- Box-by-box form of the Section 9 model inequalities: a set of parameter
points on which some raw row has positive Table S margin does not contain the
actual parameter point. This is the shape that combines with a box check
`∀ p in the box, ∃ raw, 0 < complexMargin … raw p`. The first three statements
take the cyclic cap as a hypothesis; the last three are the coincident models
with the cap discharged (`PeakModelCaps`).
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 9.2-9.3. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakModelCaps

namespace Erdos513.PeakModelExclusion
open SurrogateFourierDuality PeakModelParameters SurrogateSModels
noncomputable section

variable {f : ℂ → ℂ}

/-- The six three-component models. -/
theorem three_excludes (μ : Three.Model) (S : Set (Fin 3 → ℝ))
    (hS : ∀ p ∈ S, ∃ raw : Fin 3 → Three.Index → ℂ, 0<Three.complexMargin μ raw p)
    (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hcyc : CyclicCap (D:=K.gap 1) (Three.sampleNorm μ) (PeakModelThree.residues μ K))
    (hH : K.gap 0*Three.height μ≤Three.ceilingH μ*K.gap 1)
    (hG : K.gap 2*Three.height μ≤Three.ceilingG μ*K.gap 1)
    (hcap : K.Capped (171/100)) : pointThree μ K∉S := by
  intro hp
  obtain ⟨raw,hraw⟩ := hS _ hp
  exact absurd (PeakModelThree.peak_margin_nonpos hf K μ hcyc hH hG hcap raw) (not_le.mpr hraw)

/-- The two coincident integer models. -/
theorem two_excludes (μ : Two.Model) (S : Set (Fin 3 → ℝ))
    (hS : ∀ p ∈ S, ∃ raw : Fin 3 → Two.Index → ℂ, 0<Two.complexMargin μ raw p)
    (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hcyc : CyclicCap (D:=K.gap 1) (Two.sampleNorm μ) (PeakModelTwo.residues K))
    (hord : K.gap 0*Two.height μ=Two.ceiling μ*K.gap 1) (hsum : K.gap 0+K.gap 2=K.gap 1)
    (hcap : K.Capped (171/100)) : pointTwo μ K∉S := by
  intro hp
  obtain ⟨raw,hraw⟩ := hS _ hp
  exact absurd (PeakModelTwo.peak_margin_nonpos hf K μ hcyc hord hsum hcap raw)
    (not_le.mpr hraw)

/-- The ninth model. -/
theorem nine_excludes (S : Set (Fin 4 → ℝ))
    (hS : ∀ p ∈ S, ∃ raw : Fin 3 → SurrogateS9Model.Index → ℂ,
      0<SurrogateS9Model.complexMargin9 raw p)
    (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hcyc : CyclicCap (D:=K.gap 1) SurrogateS9Model.sampleNorm (PeakModelTwo.residues K))
    (hsum : K.gap 0+K.gap 2=K.gap 1) (hcap : K.Capped (171/100)) :
    PeakModelNine.point K∉S := by
  intro hp
  obtain ⟨raw,hraw⟩ := hS _ hp
  exact absurd (PeakModelNine.peak_margin_nonpos hf K hcyc hsum hcap raw) (not_le.mpr hraw)

/-- Coincident order two, no cyclic-cap hypothesis. -/
theorem order2_excludes (S : Set (Fin 3 → ℝ))
    (hS : ∀ p ∈ S, ∃ raw : Fin 3 → Two.Index → ℂ, 0<Two.complexMargin .order2 raw p)
    (hf : Differentiable ℂ f) (K : LocalKnots f) (hord : K.gap 0*2=K.gap 1)
    (hsum : K.gap 0+K.gap 2=K.gap 1) (hcap : K.Capped (171/100)) :
    pointTwo .order2 K∉S := by
  intro hp
  obtain ⟨raw,hraw⟩ := hS _ hp
  exact absurd (PeakModelCaps.order2_margin_nonpos hf K hord hsum hcap raw) (not_le.mpr hraw)

/-- Coincident order three (`3d=E`), no cyclic-cap hypothesis. -/
theorem order3_excludes (S : Set (Fin 3 → ℝ))
    (hS : ∀ p ∈ S, ∃ raw : Fin 3 → Two.Index → ℂ, 0<Two.complexMargin .order3 raw p)
    (hf : Differentiable ℂ f) (K : LocalKnots f) (hord : K.gap 0*3=K.gap 1)
    (hsum : K.gap 0+K.gap 2=K.gap 1) (hcap : K.Capped (171/100)) :
    pointTwo .order3 K∉S := by
  intro hp
  obtain ⟨raw,hraw⟩ := hS _ hp
  exact absurd (PeakModelCaps.order3_margin_nonpos hf K hord hsum hcap raw) (not_le.mpr hraw)

/-- Coincident order at least four, no cyclic-cap hypothesis. -/
theorem order4up_excludes (S : Set (Fin 4 → ℝ))
    (hS : ∀ p ∈ S, ∃ raw : Fin 3 → SurrogateS9Model.Index → ℂ,
      0<SurrogateS9Model.complexMargin9 raw p)
    (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hord : 4≤addOrderOf ((K.gap 0:ℕ):ZMod (K.gap 1))) (hsum : K.gap 0+K.gap 2=K.gap 1)
    (hcap : K.Capped (171/100)) : PeakModelNine.point K∉S := by
  intro hp
  obtain ⟨raw,hraw⟩ := hS _ hp
  exact absurd (PeakModelCaps.order4up_margin_nonpos hf K hord hsum hcap raw)
    (not_le.mpr hraw)

end
end Erdos513.PeakModelExclusion
