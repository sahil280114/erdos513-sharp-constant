/- Cyclic caps for the three Section 10 models at an actual local
configuration: with cyclic modulus `d=K.gap 1`, the two residue classes differ
by `E=K.gap 2`, whose additive order modulo `d` is `DropParameters.order K`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 8 and 10. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.DropModelParameters
import Erdos513.SurrogateFourierDuality

namespace Erdos513.DropModelCyclic
open SurrogateNorms SurrogateDModels DropParameters DropModelParameters
open scoped BigOperators
noncomputable section

variable {f : ℂ → ℂ}

/-- Base frequencies, relative to `K.index 1`, of the two residue components:
class `F` (the tied indices `n₀,n₁,n₂`) and class `J` (the tied index `n₃`).
Column `n` of the model has frequency `residues K i+d·n`. -/
def residues (K : LocalKnots f) (i : Fin 2) : ℤ :=
  if i=0 then -10*(K.gap 1:ℤ) else -10*(K.gap 1:ℤ)+(K.gap 2:ℤ)-(K.gap 1:ℤ)

theorem residue_zero (K : LocalKnots f) :
    ((residues K 0:ℤ):ZMod (K.gap 1))=0 := by
  simp [residues]

theorem residue_one (K : LocalKnots f) :
    ((residues K 1:ℤ):ZMod (K.gap 1))=((K.gap 2:ℕ):ZMod (K.gap 1)) := by
  have h10 : (1:Fin 2)≠0 := by decide
  simp [residues,h10]

theorem residue_ne (K : LocalKnots f) (h21 : K.gap 2<K.gap 1) :
    ((K.gap 2:ℕ):ZMod (K.gap 1))≠0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (K.gap_pos 2) h21

theorem addOrderOf_residue (K : LocalKnots f) :
    addOrderOf (((residues K 1:ℤ):ZMod (K.gap 1))-((residues K 0:ℤ):ZMod (K.gap 1)))=
      order K := by
  rw [residue_zero,residue_one,sub_zero,ZMod.addOrderOf_coe _ (K.gap_pos 1).ne']
  rfl

theorem residues_injective (K : LocalKnots f) (h21 : K.gap 2<K.gap 1) :
    Function.Injective (fun i : Fin 2 => ((residues K i:ℤ):ZMod (K.gap 1))) := by
  intro i j hij
  have hij' : ((residues K i:ℤ):ZMod (K.gap 1))=((residues K j:ℤ):ZMod (K.gap 1)) := hij
  by_cases hi : i=0
  · by_cases hj : j=0
    · rw [hi,hj]
    · rw [hi,Fin.eq_one_of_ne_zero j hj,residue_zero,residue_one] at hij'
      exact absurd hij'.symm (residue_ne K h21)
  · by_cases hj : j=0
    · rw [Fin.eq_one_of_ne_zero i hi,hj,residue_zero,residue_one] at hij'
      exact absurd hij' (residue_ne K h21)
    · rw [Fin.eq_one_of_ne_zero i hi,Fin.eq_one_of_ne_zero j hj]

/-- The cyclic scalar test of the two residue classes modulo `d` is bounded by
the Table D sample norm of the model selected by the order. -/
theorem cyclicCap (K : LocalKnots f) (h21 : K.gap 2<K.gap 1) :
    SurrogateFourierDuality.CyclicCap (D:=K.gap 1) (sampleNorm (model K)) (residues K) := by
  intro z
  have hsum : ∀ j : ZMod (K.gap 1),
      SurrogateGrid.discretePolynomial z (fun i => ((residues K i:ℤ):ZMod (K.gap 1))) j=
        z 0*ZMod.stdAddChar (((residues K 0:ℤ):ZMod (K.gap 1))*j)+
          z 1*ZMod.stdAddChar (((residues K 1:ℤ):ZMod (K.gap 1))*j) := by
    intro j
    simp only [SurrogateGrid.discretePolynomial,Fin.sum_univ_two]
  have h2o := two_le_order K h21
  by_cases h2 : order K=2
  · have hm : model K=.order2 := by simp [model,h2]
    rw [hm]
    refine (SurrogateCyclicCaps.euclidean_cap z _ (residues_injective K h21)).trans
      (le_of_eq ?_)
    change euclidean z=complexSurrogate completeKernel 0 z
    rw [completeGraph_two_formula]
    ring
  · by_cases h5 : order K≤5
    · have hm : model K=.orders3to5 := by simp [model,h2,h5]
      rw [hm]
      have h := SurrogateCyclicCaps.two_fifth_cap ((residues K 0:ℤ):ZMod (K.gap 1))
        ((residues K 1:ℤ):ZMod (K.gap 1)) (by rw [addOrderOf_residue]; omega) z
      simp only [hsum]
      exact h
    · have hm : model K=.order6up := by simp [model,h2,h5]
      rw [hm]
      have h := SurrogateCyclicCaps.two_extra_cap ((residues K 0:ℤ):ZMod (K.gap 1))
        ((residues K 1:ℤ):ZMod (K.gap 1)) (by rw [addOrderOf_residue]; omega) z
      simp only [hsum]
      exact h

end
end Erdos513.DropModelCyclic
