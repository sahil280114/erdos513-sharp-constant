/- The cyclic scalar cap of each Table D model norm for the two residue
classes `F` (repeated gap) and `J` (dropped gap) of a Section 10 configuration.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 8.1 and 10. Reused Lean foundations: Tejasvi
Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.DropPruneBasic
import Erdos513.SurrogateFourierDuality

namespace Erdos513.DropPrune
open SurrogateDModels DropParameters SurrogateNorms SurrogateGrid
open SurrogateFourierDuality SurrogateCyclicCaps
open scoped BigOperators
noncomputable section

variable {f : ℂ → ℂ}

/-- Two distinct residues carry the model norm as soon as their difference has
the order required by the model (`≥3` for `η=1/5`, `≥6` for the extra norm). -/
theorem sampleNorm_cap (m : Model) {D : ℕ} [NeZero D] (r0 r1 : ZMod D) (hne : r0≠r1)
    (h3 : m=.orders3to5 → 3≤addOrderOf (r1-r0)) (h6 : m=.order6up → 6≤addOrderOf (r1-r0))
    (z : Fin 2 → ℂ) :
    (∑ j : ZMod D,(D:ℝ)⁻¹*‖z 0*ZMod.stdAddChar (r0*j)+z 1*ZMod.stdAddChar (r1*j)‖)≤
      (sampleNorm m).complex z := by
  cases m
  · have hinj : Function.Injective (fun i : Fin 2 => if i=0 then r0 else r1) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have h := euclidean_cap z (fun i : Fin 2 => if i=0 then r0 else r1) hinj
    have he : (sampleNorm .order2).complex z=euclidean z := by
      change complexSurrogate completeKernel 0 z=_
      rw [completeGraph_two_formula]
      simp
    rw [he]
    simpa [discretePolynomial,Fin.sum_univ_two] using h
  · exact two_fifth_cap r0 r1 (h3 rfl) z
  · exact two_extra_cap r0 r1 (h6 rfl) z

/-- The cyclic cap of the model norm for any two integer residues whose
difference is the dropped gap modulo the repeated gap. -/
theorem cyclicCap (K : LocalKnots f) (hE : K.gap 2<K.gap 1) [NeZero (K.gap 1)]
    (r : Fin 2 → ℤ) (hr : ((r 1-r 0:ℤ):ZMod (K.gap 1))=(K.gap 2:ZMod (K.gap 1))) :
    CyclicCap (D:=K.gap 1) (sampleNorm (model K)) r := by
  intro z
  have hord : addOrderOf ((r 1:ZMod (K.gap 1))-(r 0:ZMod (K.gap 1)))=order K := by
    rw [←Int.cast_sub,hr]
    exact ZMod.addOrderOf_coe _ (K.gap_pos 1).ne'
  have h2 := two_le_order K hE
  have hne : (r 0:ZMod (K.gap 1))≠(r 1:ZMod (K.gap 1)) := by
    intro he
    rw [he,sub_self,addOrderOf_zero] at hord
    omega
  have h := sampleNorm_cap (model K) (r 0:ZMod (K.gap 1)) (r 1:ZMod (K.gap 1)) hne
    (fun hm => by rw [hord]; exact three_le_order K hE hm)
    (fun hm => by rw [hord]; exact six_le_order K hE hm) z
  simpa [discretePolynomial,Fin.sum_univ_two] using h

/-- Frequencies, relative to `K.index 1`, of the two residue classes: the
class `F` starts at the first tied index, the class `J` at the last one. -/
def residues (K : LocalKnots f) : Fin 2 → ℤ := ![-(K.gap 1:ℤ),(K.gap 1:ℤ)+(K.gap 2:ℤ)]

theorem residues_zero (K : LocalKnots f) : residues K 0=-(K.gap 1:ℤ) := rfl
theorem residues_one (K : LocalKnots f) : residues K 1=(K.gap 1:ℤ)+(K.gap 2:ℤ) := rfl

theorem cyclicCap_residues (K : LocalKnots f) (hE : K.gap 2<K.gap 1) [NeZero (K.gap 1)] :
    CyclicCap (D:=K.gap 1) (sampleNorm (model K)) (residues K) := by
  apply cyclicCap K hE
  rw [residues_zero,residues_one]
  simp

end
end Erdos513.DropPrune
