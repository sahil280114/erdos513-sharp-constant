/-
The residue classification of Section 9.2 on a gap triple, stated for the
predicate `PeakCover.GapClass3` of the final assembly: for `0<d<E`, `0<D<E`,
`d+D≠E` one of the six three-component Table S models applies. The four models
whose class is invariant under reversal (Euclidean, midpoint `F`, all pairs,
two edges at `F`) apply to both orientations `d,E,D` and `D,E,d`; midpoint `H`
and two edges at `G` apply to one of the two orientations. The relation-free
all-pairs estimate and the two-edge estimate of Section 8.1 are explicit
hypotheses (`CyclicPeakEstimates.RelationFreeEstimate`, `TwoEdgeEstimate`).
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 9.2. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). New formalization prepared with AI assistance.
-/
import Erdos513.ResidueClassPeak
import Erdos513.PeakCover

namespace Erdos513.ResidueClassGap

open SurrogateNorms SurrogateFourierDuality CyclicPeakCaps CyclicPeakEstimates
open SurrogateSModels ResidueClassPeak PeakCover
open scoped BigOperators

noncomputable section

/-! ### Reversal of a cap -/

section Caps
variable {N : ℕ} [NeZero N]

/-- Negating all residues does not change the cyclic mean. -/
theorem cap3_neg {F : MagnitudeNorm (Fin 3)} {x y w : ZMod N} (h : Cap3 F x y w) :
    Cap3 F (-x) (-y) (-w) := by
  intro z
  refine le_trans (le_of_eq ?_) (h z)
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun j => ?_)
  simp only [Equiv.neg_apply,mul_neg,neg_mul]

/-- For a norm that does not distinguish its last two coordinates, the cap on
`0,-x,y` gives the cap on `0,-y,x`. -/
theorem cap_reverse {F : MagnitudeNorm (Fin 3)}
    (hF : ∀ z : Fin 3 → ℂ, F.complex ![z 0,z 2,z 1] = F.complex z) {x y : ZMod N}
    (h : Cap3 F 0 (-x) y) : Cap3 F 0 (-y) x :=
  Cap3.swap12 (F:=F) hF ((cap3_neg h).of_eq neg_zero.symm (neg_neg x).symm rfl)

end Caps

/-! ### From residues to the predicate of the assembly -/

theorem gapResidues_cast (μ : Three.Model) (E d D : ℕ) (i : Fin 3) :
    ((gapResidues μ E d D i:ℤ):ZMod E)=cz d E D (Three.cls μ i) := by
  unfold gapResidues cz
  generalize Three.cls μ i=c
  rcases PeakModelThree.fin3_cases c with rfl|rfl|rfl
  · simp
  · have h10 : (1:Fin 3)≠0 := by decide
    simp [h10]
  · have h20 : (2:Fin 3)≠0 := by decide
    have h21 : (2:Fin 3)≠1 := by decide
    simp [h20,h21]

theorem gapClass3_of_holds {μ : Three.Model} {E d D : ℕ} [NeZero E] (hne : d+D≠E)
    (h : Holds μ d E D) : GapClass3 μ E d D :=
  ⟨hne,cyclicCap_of_cap3 _ _ (h.cap.of_eq (gapResidues_cast μ E d D 0)
    (gapResidues_cast μ E d D 1) (gapResidues_cast μ E d D 2)),h.ceilH,h.ceilG⟩

/-- Transport of the class along equalities of the three gaps (for a reversed
configuration `K'`: `E'=K'.gap 1`, `d'=K'.gap 0`, `D'=K'.gap 2`). -/
theorem gapClass3_congr {μ : Three.Model} {E d D E' d' D' : ℕ} [NeZero E] [NeZero E']
    (hE : E'=E) (hd : d'=d) (hD : D'=D) (h : GapClass3 μ E d D) : GapClass3 μ E' d' D' := by
  subst hE hd hD
  exact h

/-- The four models with `PeakCover.symmetric μ=true` apply to a gap triple and
to its reversal alike. -/
theorem holds_reverse {μ : Three.Model} (hμ : PeakCover.symmetric μ=true) {d E D : ℕ}
    [NeZero E] (h : Holds μ d E D) : Holds μ D E d := by
  cases μ
  · exact ⟨(cap_reverse (F:=Three.sampleNorm .euclidean) (fun z => complete_swap12 0 z)
      (h.cap.of_eq (cz_F d E D).symm (cz_H d E D).symm (cz_G d E D).symm)).of_eq
      (cz_F D E d) (cz_H D E d) (cz_G D E d),h.ceilG,h.ceilH⟩
  · exact ⟨(cap_reverse (F:=Three.sampleNorm .apMiddleF) (fun z => ap_swap12 z)
      (h.cap.of_eq (cz_F d E D).symm (cz_H d E D).symm (cz_G d E D).symm)).of_eq
      (cz_F D E d) (cz_H D E d) (cz_G D E d),h.ceilG,h.ceilH⟩
  · exact absurd hμ (by decide)
  · exact ⟨(cap_reverse (F:=Three.sampleNorm .allPairs)
      (fun z => complete_swap12 (21/125) z)
      (h.cap.of_eq (cz_F d E D).symm (cz_H d E D).symm (cz_G d E D).symm)).of_eq
      (cz_F D E d) (cz_H D E d) (cz_G D E d),h.ceilG,h.ceilH⟩
  · exact ⟨(cap_reverse (F:=Three.sampleNorm .twoEdgesF) (fun z => star_swap12 (1/5) z)
      (h.cap.of_eq (cz_F d E D).symm (cz_H d E D).symm (cz_G d E D).symm)).of_eq
      (cz_F D E d) (cz_H D E d) (cz_G D E d),h.ceilG,h.ceilH⟩
  · exact absurd hμ (by decide)

/-! ### The classification -/

/-- Section 9.2, non-coincident case, on a gap triple `0<d<E`, `0<D<E`,
`d+D≠E` (left, middle, right gap `d,E,D`). One of the six three-component
models applies: a reversal-invariant model in both orientations, midpoint `H`
or two edges at `G` in the orientation `d,E,D` or in the reversed orientation
`D,E,d`. -/
theorem gap_classification (hrf : RelationFreeEstimate) (hte : TwoEdgeEstimate)
    {E d D : ℕ} [NeZero E] (hd : 0<d) (hdE : d<E) (hD : 0<D) (hDE : D<E) (hne : d+D≠E) :
    (GapClass3 .euclidean E d D ∧ GapClass3 .euclidean E D d) ∨
    (GapClass3 .apMiddleF E d D ∧ GapClass3 .apMiddleF E D d) ∨
    (GapClass3 .allPairs E d D ∧ GapClass3 .allPairs E D d) ∨
    (GapClass3 .twoEdgesF E d D ∧ GapClass3 .twoEdgesF E D d) ∨
    GapClass3 .apMiddleH E d D ∨ GapClass3 .apMiddleH E D d ∨
    GapClass3 .twoEdgesG E d D ∨ GapClass3 .twoEdgesG E D d := by
  have hne' : D+d≠E := by omega
  rcases classification hrf hte hd hdE hD hDE hne with h | h | h | h | h | h | h | h
  · exact Or.inl ⟨gapClass3_of_holds hne h,gapClass3_of_holds hne' (holds_reverse rfl h)⟩
  · exact Or.inr (Or.inl
      ⟨gapClass3_of_holds hne h,gapClass3_of_holds hne' (holds_reverse rfl h)⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (gapClass3_of_holds hne h)))))
  · exact Or.inr (Or.inr (Or.inl
      ⟨gapClass3_of_holds hne h,gapClass3_of_holds hne' (holds_reverse rfl h)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨gapClass3_of_holds hne h,gapClass3_of_holds hne' (holds_reverse rfl h)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (gapClass3_of_holds hne h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (gapClass3_of_holds hne' h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (gapClass3_of_holds hne' h)))))))

/-- The same statement with one witness model: some model applies to `d,E,D`
or to the reversed triple, and a reversal-invariant one applies to both. -/
theorem gap_classification_exists (hrf : RelationFreeEstimate) (hte : TwoEdgeEstimate)
    {E d D : ℕ} [NeZero E] (hd : 0<d) (hdE : d<E) (hD : 0<D) (hDE : D<E) (hne : d+D≠E) :
    ∃ μ : Three.Model, (GapClass3 μ E d D ∨ GapClass3 μ E D d) ∧
      (PeakCover.symmetric μ=true → GapClass3 μ E d D ∧ GapClass3 μ E D d) := by
  rcases gap_classification hrf hte hd hdE hD hDE hne with
    h | h | h | h | h | h | h | h
  · exact ⟨.euclidean,Or.inl h.1,fun _ => h⟩
  · exact ⟨.apMiddleF,Or.inl h.1,fun _ => h⟩
  · exact ⟨.allPairs,Or.inl h.1,fun _ => h⟩
  · exact ⟨.twoEdgesF,Or.inl h.1,fun _ => h⟩
  · exact ⟨.apMiddleH,Or.inl h,fun hs => absurd hs (by decide)⟩
  · exact ⟨.apMiddleH,Or.inr h,fun hs => absurd hs (by decide)⟩
  · exact ⟨.twoEdgesG,Or.inl h,fun hs => absurd hs (by decide)⟩
  · exact ⟨.twoEdgesG,Or.inr h,fun hs => absurd hs (by decide)⟩

end
end Erdos513.ResidueClassGap

#print axioms Erdos513.ResidueClassGap.gap_classification
#print axioms Erdos513.ResidueClassGap.gap_classification_exists
