/- From an accepted Boolean prune test to the exclusion statement of one
Table D box, in the exact shape consumed by the cover of Section 10.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 10 and supplementary Table D. Reused Lean
foundations: Tejasvi Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.DropPruneTests

namespace Erdos513.DropPrune.Box
open SurrogateDModels

/-- A box accepted by the energy test contains the parameter point of no
capped equal-gap/drop configuration of the model. -/
theorem of_energy (m : Model) (lo hi : Fin 3 → ℚ) (h : energyPrune m lo hi=true) :
    ∀ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f),
      K.gap 0=K.gap 1 → K.gap 2<K.gap 1 → K.Capped (85459/50000) →
      DropParameters.model K=m →
      ¬(∀ i, ((lo i:ℚ):ℝ)≤DropParameters.point K i ∧
        DropParameters.point K i≤((hi i:ℚ):ℝ)) :=
  fun hf K hd hE hcap hm => energyPrune_excludes m lo hi h hf K hd hE hcap hm

/-- A box accepted by the known test contains the parameter point of no
capped equal-gap/drop configuration of the model. -/
theorem of_known (m : Model) (lo hi : Fin 3 → ℚ) (h : knownPrune m lo hi=true) :
    ∀ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f),
      K.gap 0=K.gap 1 → K.gap 2<K.gap 1 → K.Capped (85459/50000) →
      DropParameters.model K=m →
      ¬(∀ i, ((lo i:ℚ):ℝ)≤DropParameters.point K i ∧
        DropParameters.point K i≤((hi i:ℚ):ℝ)) :=
  fun hf K hd hE hcap hm => knownPrune_excludes m lo hi h hf K hd hE hcap hm

end Erdos513.DropPrune.Box
