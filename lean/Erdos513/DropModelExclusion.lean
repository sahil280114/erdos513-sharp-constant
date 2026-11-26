/- Box-by-box form of the Section 10 model inequality: a region of the
parameter cube on which some complex raw row has positive Table D margin
contains no actual parameter point. These are immediate corollaries of
`DropModelMargin.drop_margin_nonpos`, shaped like the prune exclusions.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 10. Reused Lean foundations: Tejasvi Singh Tomar
(Apache-2.0). Prepared with AI assistance. -/
import Erdos513.DropModelMargin

namespace Erdos513.DropModelMargin
open SurrogateDModels DropParameters
noncomputable section

variable {f : ℂ → ℂ}

/-- `drop_margin_nonpos` with the model named, as it is used box by box. -/
theorem drop_margin_nonpos_of_model (hf : Differentiable ℂ f) (K : LocalKnots f)
    (h01 : K.gap 0=K.gap 1) (h21 : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000))
    {m : Model} (hm : model K=m) (raw : Fin 3 → Index → ℂ) :
    complexMargin m raw (point K)≤0 := by
  subst hm
  exact drop_margin_nonpos hf K h01 h21 hcap raw

/-- A set of parameter points on each of which some complex raw row has
positive margin in the model `m` contains no actual parameter point of a
capped configuration with gaps `d,d,E`, `0<E<d`, whose model is `m`. -/
theorem margin_excludes (m : Model) (S : Set (Fin 3 → ℝ))
    (hS : ∀ p ∈ S, ∃ raw : Fin 3 → Index → ℂ, 0<complexMargin m raw p)
    (hf : Differentiable ℂ f) (K : LocalKnots f) (h01 : K.gap 0=K.gap 1)
    (h21 : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) (hm : model K=m) :
    point K∉S := by
  intro hp
  obtain ⟨raw,hraw⟩ := hS (point K) hp
  exact absurd (drop_margin_nonpos_of_model hf K h01 h21 hcap hm raw) (not_le.mpr hraw)

end
end Erdos513.DropModelMargin
