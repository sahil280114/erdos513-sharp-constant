/- Executable, kernel-checked upper bounds for the Section 8 sample norms.
Each proposed correction is checked by the existing sound integer verifier;
the Euclidean bound handles every rejected correction and the zero sample.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.SurrogateNormsIntegerSamples
import Erdos513.SurrogateNormsAPConvex
import Erdos513.SurrogateNormsExtraConvex

namespace Erdos513.SurrogateComputedSamples
open SurrogateNorms SurrogateIntegerSamples Certificates.IntervalKernel
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def rootBound (z : ι → GI) : ℤ := sqrtUp (totalEnergy z).toNat

theorem energy_nonneg (z : ι → GI) : 0≤totalEnergy z := by
  exact Finset.sum_nonneg (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem euclidean_le_rootBound (z : ι → GI) :
    euclidean (fun i => (z i).toC)≤(rootBound z:ℝ) := by
  have hr : 0≤rootBound z := by unfold rootBound; positivity
  have hs : totalEnergy z≤(rootBound z)^2 := by
    have h := sqrtUp_spec (totalEnergy z).toNat
    have h' : ((totalEnergy z).toNat:ℤ)≤(sqrtUp (totalEnergy z).toNat:ℤ)^2 := by
      exact_mod_cast (show (totalEnergy z).toNat≤(sqrtUp (totalEnergy z).toNat)^2 by
        simpa only [pow_two] using h)
    simpa only [Int.toNat_of_nonneg (energy_nonneg z),rootBound] using h'
  rw [euclidean,←totalEnergy_cast]
  exact (Real.sqrt_le_iff).mpr ⟨by exact_mod_cast hr,by exact_mod_cast hs⟩

def ceilDiv (n d : ℤ) : ℤ := (n+d-1)/d

def graphBound (mask : ι → ι → Bool) (num den : ℤ) (z : ι → GI) : ℤ :=
  let R := rootBound z
  let F := 2*den*(totalEnergy z)^2
  let L := num*graphSum mask z
  let B := ceilDiv (R*(F-L)) F
  if graphCheck mask num den z R L F B then B else R

theorem graphBound_sound (mask : ι → ι → Bool) (num den : ℤ) (z : ι → GI)
    (hmask : admissible (kernel mask)) (heta : 0≤(num:ℝ)/(den:ℝ)) :
    complexSurrogate (kernel mask) ((num:ℝ)/(den:ℝ)) (fun i => (z i).toC)≤
      (graphBound mask num den z:ℝ) := by
  unfold graphBound
  dsimp only
  split_ifs with h
  · exact graphCheck_sound mask num den z _ _ _ _ h
  · exact (complexSurrogate_le_euclidean hmask heta _).trans (euclidean_le_rootBound z)

def extraBound (z : Fin 2 → GI) : ℤ :=
  let S := componentEnergy (z 0)+componentEnergy (z 1)
  let P := componentEnergy (z 0)*componentEnergy (z 1)
  let R := rootBound z
  let F := 64*S^4
  let L := 16*P*S^2+15*P^2
  let B := ceilDiv (R*(F-L)) F
  if extraCheck z R L F B then B else R

theorem extraBound_sound (z : Fin 2 → GI) :
    complexExtra (fun i => (z i).toC)≤(extraBound z:ℝ) := by
  unfold extraBound
  dsimp only
  split_ifs with h
  · exact extraCheck_sound z _ _ _ _ h
  · exact (complexExtra_le_euclidean _).trans (euclidean_le_rootBound z)

def apBound (z : Fin 3 → GI) : ℤ :=
  let X := componentEnergy (z 0)
  let Y := componentEnergy (z 1)
  let Z := componentEnergy (z 2)
  let S := X+Y+Z
  let R := rootBound z
  let U : ℤ := sqrtUp (Y*Z).toNat
  let F := 16*S^2
  let L := 4*Y*Z+X*max 0 (Y+Z-2*U)
  let B := ceilDiv (R*(F-L)) F
  if apCheck z R L U F B then B else R

theorem apBound_sound (z : Fin 3 → GI) :
    complexAP (fun i => (z i).toC)≤(apBound z:ℝ) := by
  unfold apBound
  dsimp only
  split_ifs with h
  · exact apCheck_sound z _ _ _ _ _ h
  · exact (complexAP_le_euclidean _).trans (euclidean_le_rootBound z)

end Erdos513.SurrogateComputedSamples
