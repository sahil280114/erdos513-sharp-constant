/- The Section 9 exclusion from the nine covered tables, the classification
of the non-coincident residue configurations, and the ambient bounds of the
ninth model. Everything analytic about a single model is in the covers; this
file only splits a strict peak into its cases (Section 9.2) and orients it by
finite reversal.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Theorem `thm:peak`. Reused Lean foundations: Tejasvi
Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakCoverModels

namespace Erdos513.PeakCover
open SurrogateSModels Certificates.RationalBoxCover
noncomputable section

/-- Section 9.2 for `d+D≠E`, at the level of the gaps `d,E,D`: one of the six
three-component models applies, in the given or in the reversed orientation
(its cyclic cap on the residue classes modulo `E` and its two ceilings), and a
symmetric model applies in both. This is `ResidueClassGap.gap_classification_exists`. -/
def ThreeClassification : Prop :=
  ∀ (E d D : ℕ) [NeZero E],0<d → d<E → 0<D → D<E → d+D≠E →
    ∃ μ : Three.Model,(GapClass3 μ E d D ∨ GapClass3 μ E D d) ∧
      (symmetric μ=true → GapClass3 μ E d D ∧ GapClass3 μ E D d)

/-- `PeakExclusion` from the covered tables of the nine models and the two
facts about configurations that the tables do not contain: the classification
of the non-coincident case and the ambient bounds of the ninth model. -/
theorem peakExclusion_of_covers (hclass : ThreeClassification)
    (h3 : ∀ μ : Three.Model,∀ x,(unitBox 2).Contains x → Tree3 μ x)
    (h2 : ∀ μ : Two.Model,∀ x,(unitBox 3).Contains x → Tree2 μ x)
    (h9 : ∀ x,nineBox.Contains x → Excluded9 x) (hamb : NineAmbient) : PeakExclusion := by
  intro f hf K C hC hcap hpeak
  have hP : Peak K := ⟨⟨C,hC,hcap⟩,hpeak.1,hpeak.2⟩
  by_cases hsum : K.gap 0+K.gap 2=K.gap 1
  · exact no_coincident_peak h2 h9 hamb hf K hP hsum
  · obtain ⟨μ,hor,hsym⟩ := hclass (K.gap 1) (K.gap 0) (K.gap 2) (K.gap_pos 0) hpeak.1
      (K.gap_pos 2) hpeak.2 hsum
    rcases hor with h|h
    · exact no_peak3 μ (h3 μ) hf K hP h (fun hs => (hsym hs).2)
    · obtain ⟨g,hg,K',hP',⟨e0,e1,e2⟩,-⟩ := hP.reversed hf
      exact no_peak3 μ (h3 μ) hg K' hP' (h.congr e1 e0 e2)
        (fun hs => (hsym hs).1.congr e1 e2 e0)

end
end Erdos513.PeakCover

#print axioms Erdos513.PeakCover.peakExclusion_of_covers
