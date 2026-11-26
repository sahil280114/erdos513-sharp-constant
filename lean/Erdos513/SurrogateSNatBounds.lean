/- Natural-number sample bounds for the Table S norms. The three-component
norms (Euclidean, arithmetic progression with coordinate 0 the middle, complete
graph, star graph with coordinate 0 the centre) mirror the integer bounds of
`SurrogateComputedSamples` but use only kernel-accelerated natural arithmetic on
component energies, and are proved sound for the genuine norms. The
two-component Table S norms are those of Table D (`SurrogateNatBounds`).
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.SurrogateNatBounds
import Erdos513.SurrogateSModels

namespace Erdos513.SurrogateSNatBounds
open SurrogateNorms SurrogateIntegerSamples SurrogateComputedSamples SurrogateKronecker
open Certificates.IntervalKernel SurrogateNatBounds
open scoped BigOperators

theorem totalEnergy_three (z : Fin 3 → GI) :
    totalEnergy z=((energyNat (z 0)+energyNat (z 1)+energyNat (z 2):ℕ):ℤ) := by
  rw [totalEnergy,Fin.sum_univ_three,Nat.cast_add,Nat.cast_add,energyNat_cast,energyNat_cast,
    energyNat_cast]

theorem graphSum_complete (z : Fin 3 → GI) :
    graphSum SurrogateSModels.Three.mask z=
      ((2*(energyNat (z 0)*energyNat (z 1)+energyNat (z 0)*energyNat (z 2)+
        energyNat (z 1)*energyNat (z 2)):ℕ):ℤ) := by
  simp [graphSum,SurrogateSModels.Three.mask,Fin.sum_univ_three,←energyNat_cast]
  ring

theorem graphSum_star (z : Fin 3 → GI) :
    graphSum SurrogateSModels.Three.starMask z=
      ((2*(energyNat (z 0)*(energyNat (z 1)+energyNat (z 2))):ℕ):ℤ) := by
  simp [graphSum,SurrogateSModels.Three.starMask,Fin.sum_univ_three,←energyNat_cast]
  ring

/-! ### Euclidean -/

theorem euclidean_le_of_sq3 (z : Fin 3 → GI) (R : ℕ)
    (h : energyNat (z 0)+energyNat (z 1)+energyNat (z 2)≤R*R) :
    euclidean (fun i => (z i).toC)≤(R:ℝ) := by
  have hs : totalEnergy z≤((R:ℕ):ℤ)^2 := by
    rw [totalEnergy_three,pow_two]
    exact_mod_cast h
  rw [euclidean,←totalEnergy_cast]
  exact (Real.sqrt_le_iff).mpr ⟨by positivity,by exact_mod_cast hs⟩

def rootNat3 (E : Fin 3 → ℕ) : ℕ := sqrtFast (E 0+E 1+E 2)

theorem euclidean_le_rootNat3 (z : Fin 3 → GI) :
    euclidean (fun i => (z i).toC)≤((rootNat3 (fun i => energyNat (z i)):ℕ):ℝ) :=
  euclidean_le_of_sq3 z _ (sqrtFast_spec _)

/-! ### Arithmetic progression, coordinate 0 the middle -/

/-- Truncated natural subtraction is the clipped integer difference. -/
theorem cast_tsub_max (a b u : ℕ) : ((a+b-2*u:ℕ):ℤ)=max 0 ((a:ℤ)+(b:ℤ)-2*(u:ℤ)) := by
  rcases le_total (2*u) (a+b) with h|h
  · have h0 : (0:ℤ)≤(a:ℤ)+(b:ℤ)-2*(u:ℤ) := by omega
    rw [max_eq_right h0]
    omega
  · have h0 : (a:ℤ)+(b:ℤ)-2*(u:ℤ)≤0 := by omega
    rw [max_eq_left h0]
    omega

/-- The arithmetic-progression bound of `apBound`, in naturals. The truncated
subtraction is the clipped lower estimate `max 0 (Y+Z-2U)` of `(√Y-√Z)^2`. -/
def apNat (E : Fin 3 → ℕ) : ℕ :=
  let S := E 0+E 1+E 2
  let P := E 1*E 2
  let R := sqrtFast S
  let U := sqrtFast P
  let F := 16*S^2
  let L := 4*P+E 0*(E 1+E 2-2*U)
  let B := (R*(F-L)+F-1)/F
  if 0<F ∧ L≤F ∧ S≤R^2 ∧ P≤U^2 ∧ R*(F-L)≤F*B then B else R

theorem apCheck_of_nat (z : Fin 3 → GI) (R L U F B : ℕ)
    (hF : 0<F) (hL : L≤F)
    (hS : energyNat (z 0)+energyNat (z 1)+energyNat (z 2)≤R^2)
    (hU : energyNat (z 1)*energyNat (z 2)≤U^2)
    (hcorr : 16*L*(energyNat (z 0)+energyNat (z 1)+energyNat (z 2))^2≤
      F*(4*energyNat (z 1)*energyNat (z 2)+
        energyNat (z 0)*(energyNat (z 1)+energyNat (z 2)-2*U)))
    (hB : R*(F-L)≤F*B) :
    apCheck z (R:ℤ) (L:ℤ) (U:ℤ) (F:ℤ) (B:ℤ)=true := by
  simp only [apCheck,decide_eq_true_eq,←energyNat_cast]
  refine ⟨by exact_mod_cast hF,by positivity,by positivity,by exact_mod_cast hL,
    by exact_mod_cast hS,by positivity,by exact_mod_cast hU,?_,?_⟩
  · rw [←cast_tsub_max]
    exact_mod_cast hcorr
  · rw [←Nat.cast_sub hL]
    exact_mod_cast hB

theorem apNat_sound (z : Fin 3 → GI) :
    complexAP (fun i => (z i).toC)≤((apNat (fun i => energyNat (z i)):ℕ):ℝ) := by
  unfold apNat
  dsimp only
  split_ifs with h
  · obtain ⟨hF,hL,hS,hU,hB⟩ := h
    have hc := apCheck_of_nat z _ _ _ _ _ hF hL hS hU (le_of_eq (by ring)) hB
    have hs := apCheck_sound z _ _ _ _ _ hc
    exact_mod_cast hs
  · exact (complexAP_le_euclidean _).trans (euclidean_le_of_sq3 z _ (sqrtFast_spec _))

/-! ### Graph norms on three components -/

/-- The graph bound of `graphBound` from the total energy `S` and the doubled
edge sum `G` (the value of `graphSum`), in naturals. -/
def correctedNat (num den S G : ℕ) : ℕ :=
  let R := sqrtFast S
  let F := 2*den*S^2
  let L := num*G
  let B := (R*(F-L)+F-1)/F
  if 0<den ∧ 0<F ∧ L≤F ∧ S≤R^2 ∧ R*(F-L)≤F*B then B else R

theorem graphCheck_of_nat3 (mask : Fin 3 → Fin 3 → Bool) (z : Fin 3 → GI)
    (num den G R L F B : ℕ) (hG : graphSum mask z=((G:ℕ):ℤ))
    (hd : 0<den) (hF : 0<F) (hL : L≤F)
    (hS : energyNat (z 0)+energyNat (z 1)+energyNat (z 2)≤R^2)
    (hcorr : 2*den*L*(energyNat (z 0)+energyNat (z 1)+energyNat (z 2))^2≤num*F*G)
    (hB : R*(F-L)≤F*B) :
    graphCheck mask (num:ℤ) (den:ℤ) z (R:ℤ) (L:ℤ) (F:ℤ) (B:ℤ)=true := by
  simp only [graphCheck,decide_eq_true_eq,totalEnergy_three,hG]
  refine ⟨by exact_mod_cast hd,by exact_mod_cast hF,by positivity,by positivity,
    by exact_mod_cast hL,by exact_mod_cast hS,by exact_mod_cast hcorr,?_⟩
  rw [←Nat.cast_sub hL]
  exact_mod_cast hB

theorem correctedNat_sound (mask : Fin 3 → Fin 3 → Bool) (num den G : ℕ) (z : Fin 3 → GI)
    (hk : admissible (kernel mask)) (hG : graphSum mask z=((G:ℕ):ℤ)) :
    complexSurrogate (kernel mask) ((num:ℝ)/(den:ℝ)) (fun i => (z i).toC)≤
      ((correctedNat num den (energyNat (z 0)+energyNat (z 1)+energyNat (z 2)) G:ℕ):ℝ) := by
  unfold correctedNat
  dsimp only
  split_ifs with h
  · obtain ⟨hd,hF,hL,hS,hB⟩ := h
    have hc := graphCheck_of_nat3 mask z num den G _ _ _ _ hG hd hF hL hS
      (le_of_eq (by ring)) hB
    have hs := graphCheck_sound mask (num:ℤ) (den:ℤ) z _ _ _ _ hc
    simp only [Int.cast_natCast] at hs
    exact hs
  · exact (complexSurrogate_le_euclidean hk (by positivity : (0:ℝ)≤(num:ℝ)/(den:ℝ)) _).trans
      (euclidean_le_of_sq3 z _ (sqrtFast_spec _))

/-- Complete graph on three components with weight `num/den`. -/
def completeNat3 (num den : ℕ) (E : Fin 3 → ℕ) : ℕ :=
  correctedNat num den (E 0+E 1+E 2) (2*(E 0*E 1+E 0*E 2+E 1*E 2))

theorem completeNat3_sound (num den : ℕ) (z : Fin 3 → GI) :
    complexSurrogate completeKernel ((num:ℝ)/(den:ℝ)) (fun i => (z i).toC)≤
      ((completeNat3 num den (fun i => energyNat (z i)):ℕ):ℝ) := by
  have h := correctedNat_sound SurrogateSModels.Three.mask num den _ z
    (by rw [SurrogateSModels.Three.kernel_mask]; exact admissible_completeKernel)
    (graphSum_complete z)
  rw [SurrogateSModels.Three.kernel_mask] at h
  exact h

/-- Star graph on three components, centre coordinate 0, with weight `num/den`. -/
def starNat (num den : ℕ) (E : Fin 3 → ℕ) : ℕ :=
  correctedNat num den (E 0+E 1+E 2) (2*(E 0*(E 1+E 2)))

theorem starNat_sound (num den : ℕ) (z : Fin 3 → GI) :
    complexSurrogate starKernel ((num:ℝ)/(den:ℝ)) (fun i => (z i).toC)≤
      ((starNat num den (fun i => energyNat (z i)):ℕ):ℝ) := by
  have h := correctedNat_sound SurrogateSModels.Three.starMask num den _ z
    (by rw [SurrogateSModels.Three.kernel_starMask]; exact admissible_starKernel)
    (graphSum_star z)
  rw [SurrogateSModels.Three.kernel_starMask] at h
  exact h

/-! ### The natural-number sample bound of each Table S model -/

namespace Three
open SurrogateSModels.Three

def natBound : Model → (Fin 3 → ℕ) → ℕ
  | .euclidean => rootNat3
  | .apMiddleF => apNat
  | .apMiddleH => apNat
  | .allPairs => completeNat3 21 125
  | .twoEdgesF => starNat 1 5
  | .twoEdgesG => starNat 1 5

theorem natBound_sound (m : Model) (z : Fin 3 → GI) :
    (sampleNorm m).complex (fun i => (z i).toC)≤
      ((natBound m (fun i => energyNat (z i)):ℕ):ℝ) := by
  cases m
  · exact ((sampleNorm .euclidean).complex_le_euclidean _).trans (euclidean_le_rootNat3 z)
  · exact apNat_sound z
  · exact apNat_sound z
  · have h := completeNat3_sound 21 125 z
    simpa only [sampleNorm,natBound,graphMagnitudeNorm,MagnitudeNorm.complex,
      complexSurrogate,Nat.cast_ofNat] using h
  · have h := starNat_sound 1 5 z
    simpa only [sampleNorm,natBound,graphMagnitudeNorm,MagnitudeNorm.complex,
      complexSurrogate,Nat.cast_one,Nat.cast_ofNat] using h
  · have h := starNat_sound 1 5 z
    simpa only [sampleNorm,natBound,graphMagnitudeNorm,MagnitudeNorm.complex,
      complexSurrogate,Nat.cast_one,Nat.cast_ofNat] using h

end Three

namespace Two
open SurrogateSModels.Two

/-- The coincident models use the two-component Table D norms unchanged. -/
def natBound (m : Model) : (Fin 2 → ℕ) → ℕ := SurrogateNatBounds.natBound (normModel m)

theorem natBound_sound (m : Model) (z : Fin 2 → GI) :
    (sampleNorm m).complex (fun i => (z i).toC)≤
      ((natBound m (fun i => energyNat (z i)):ℕ):ℝ) :=
  SurrogateNatBounds.natBound_sound (normModel m) z

end Two

end Erdos513.SurrogateSNatBounds
