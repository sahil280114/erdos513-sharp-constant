/- Interface between the cyclic-cap hypotheses of the Section 9 model
inequalities and the residue caps `Cap2`, `Cap3` of `CyclicPeakCaps`. Modulo
`E=K.gap 1` the residue classes are `F ↦ 0`, `H ↦ -d`, `G ↦ D` (and `J ↦ -d`
in the coincident case), listed in the coordinate order of each model. This
file is the only `PeakModel` file that imports the `cyc` stream.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 8.1 and 9.2. Reused Lean foundations: Tejasvi
Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakModelCaps
import Erdos513.CyclicPeakCaps

namespace Erdos513.PeakModelCycBridge
open SurrogateNorms SurrogateFourierDuality CyclicPeakCaps SurrogateSModels
noncomputable section

variable {f : ℂ → ℂ}

/-- Residue modulo `E` of each class: `F ↦ 0`, `H ↦ -d`, `G ↦ D`. -/
def classZ (K : LocalKnots f) (c : Fin 3) : ZMod (K.gap 1) :=
  if c=0 then 0 else if c=1 then -((K.gap 0:ℕ):ZMod (K.gap 1))
  else ((K.gap 2:ℕ):ZMod (K.gap 1))

theorem classResidue_cast (K : LocalKnots f) (c : Fin 3) :
    ((PeakModelThree.classResidue K c:ℤ):ZMod (K.gap 1))=classZ K c := by
  rcases PeakModelThree.fin3_cases c with rfl|rfl|rfl
  · simp [PeakModelThree.classResidue,classZ]
  · have h10 : (1:Fin 3)≠0 := by decide
    simp [PeakModelThree.classResidue,classZ,h10]
  · have h20 : (2:Fin 3)≠0 := by decide
    have h21 : (2:Fin 3)≠1 := by decide
    simp [PeakModelThree.classResidue,classZ,h20,h21]

/-- The cyclic-cap hypothesis of a three-component model is a `Cap3` on the
class residues in the coordinate order `Three.cls μ` of the model. -/
theorem cyclicCap_three (μ : Three.Model) (K : LocalKnots f)
    (h : Cap3 (Three.sampleNorm μ) (classZ K (Three.cls μ 0)) (classZ K (Three.cls μ 1))
      (classZ K (Three.cls μ 2))) :
    CyclicCap (D:=K.gap 1) (Three.sampleNorm μ) (PeakModelThree.residues μ K) :=
  cyclicCap_of_cap3 _ _
    (h.of_eq (classResidue_cast K _) (classResidue_cast K _) (classResidue_cast K _))

/-- The cyclic-cap hypothesis of the coincident models is a `Cap2` on `0,-d`. -/
theorem cyclicCap_two (K : LocalKnots f) (F : MagnitudeNorm (Fin 2))
    (h : Cap2 F (0:ZMod (K.gap 1)) (-((K.gap 0:ℕ):ZMod (K.gap 1)))) :
    CyclicCap (D:=K.gap 1) F (PeakModelTwo.residues K) :=
  cyclicCap_of_cap2 F _ (h.of_eq (PeakModelCaps.residue_zero K) (PeakModelCaps.residue_one K))

end
end Erdos513.PeakModelCycBridge

#print axioms Erdos513.PeakModelCycBridge.cyclicCap_three
#print axioms Erdos513.PeakModelCycBridge.cyclicCap_two
