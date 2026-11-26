/- Natural-number sample bounds for the Table D norms. They mirror the integer
bounds of `SurrogateComputedSamples` but use only kernel-accelerated natural
arithmetic on component energies, and are proved sound for the genuine norms.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.SurrogateKronecker
import Erdos513.SurrogateDModels

namespace Erdos513.SurrogateNatBounds
open SurrogateNorms SurrogateIntegerSamples SurrogateComputedSamples SurrogateKronecker
open Certificates.IntervalKernel SurrogateDModels
open scoped BigOperators

theorem totalEnergy_two (z : Fin 2 → GI) :
    totalEnergy z=((energyNat (z 0)+energyNat (z 1):ℕ):ℤ) := by
  rw [totalEnergy,Fin.sum_univ_two,Nat.cast_add,energyNat_cast,energyNat_cast]

theorem graphSum_two (z : Fin 2 → GI) :
    graphSum mask z=((2*(energyNat (z 0)*energyNat (z 1)):ℕ):ℤ) := by
  simp [graphSum,mask,Fin.sum_univ_two,←energyNat_cast]
  ring

/-- One Newton step for the integer square root. -/
def newton (n x : ℕ) : ℕ := (x+n/x)/2

/-- One step of the binary search for the largest `k` with `4^k ≤ n`. -/
def expStep (n k s : ℕ) : ℕ := if 2^(2*(k+s))≤n then k+s else k

/-- The largest `k<256` with `4^k ≤ n` (zero if there is none), by eight
comparisons. `Nat.log2` is avoided because the kernel evaluates it by recursion. -/
def expSearch (n : ℕ) : ℕ :=
  expStep n (expStep n (expStep n (expStep n (expStep n (expStep n (expStep n
    (expStep n 0 128) 64) 32) 16) 8) 4) 2) 1

/-- An upper integer square root: nine unrolled Newton steps from the power of
two just above the root. No recursion is used, so the kernel evaluates it with
a few accelerated operations; soundness needs only the final explicit checks. -/
def sqrtFast (n : ℕ) : ℕ :=
  let x := newton n (newton n (newton n (newton n (newton n (newton n (newton n
    (newton n (newton n (2^(expSearch n+1))))))))))
  if n≤x*x then x else if n≤(x+1)*(x+1) then x+1 else n

theorem sqrtFast_spec (n : ℕ) : n≤sqrtFast n*sqrtFast n := by
  unfold sqrtFast
  dsimp only
  split_ifs with h1 h2
  · exact h1
  · exact h2
  · exact Nat.le_mul_self n

theorem euclidean_le_of_sq (z : Fin 2 → GI) (R : ℕ)
    (h : energyNat (z 0)+energyNat (z 1)≤R*R) : euclidean (fun i => (z i).toC)≤(R:ℝ) := by
  have hs : totalEnergy z≤((R:ℕ):ℤ)^2 := by
    rw [totalEnergy_two,pow_two]
    exact_mod_cast h
  rw [euclidean,←totalEnergy_cast]
  exact (Real.sqrt_le_iff).mpr ⟨by positivity,by exact_mod_cast hs⟩

def rootNat (E : Fin 2 → ℕ) : ℕ := sqrtFast (E 0+E 1)

theorem euclidean_le_rootNat (z : Fin 2 → GI) :
    euclidean (fun i => (z i).toC)≤((rootNat (fun i => energyNat (z i)):ℕ):ℝ) :=
  euclidean_le_of_sq z _ (sqrtFast_spec _)

/-- The `(1/4,15/64)` two-component bound of `extraBound`, in naturals. -/
def extraNat (E : Fin 2 → ℕ) : ℕ :=
  let S := E 0+E 1
  let P := E 0*E 1
  let R := sqrtFast S
  let F := 64*S^4
  let L := 16*P*S^2+15*P^2
  let B := (R*(F-L)+F-1)/F
  if 0<F ∧ L≤F ∧ S≤R^2 ∧ R*(F-L)≤F*B then B else R

theorem extraCheck_of_nat (z : Fin 2 → GI) (R L F B : ℕ)
    (hF : 0<F) (hL : L≤F) (hS : energyNat (z 0)+energyNat (z 1)≤R^2)
    (hcorr : 64*L*(energyNat (z 0)+energyNat (z 1))^4≤
      F*(16*(energyNat (z 0)*energyNat (z 1))*(energyNat (z 0)+energyNat (z 1))^2+
        15*(energyNat (z 0)*energyNat (z 1))^2))
    (hB : R*(F-L)≤F*B) :
    extraCheck z (R:ℤ) (L:ℤ) (F:ℤ) (B:ℤ)=true := by
  simp only [extraCheck,decide_eq_true_eq,←energyNat_cast]
  refine ⟨by exact_mod_cast hF,by positivity,by positivity,by exact_mod_cast hL,
    by exact_mod_cast hS,by exact_mod_cast hcorr,?_⟩
  rw [←Nat.cast_sub hL]
  exact_mod_cast hB

theorem extraNat_sound (z : Fin 2 → GI) :
    complexExtra (fun i => (z i).toC)≤((extraNat (fun i => energyNat (z i)):ℕ):ℝ) := by
  unfold extraNat
  dsimp only
  split_ifs with h
  · obtain ⟨hF,hL,hS,hB⟩ := h
    have hc := extraCheck_of_nat z _ _ _ _ hF hL hS (le_of_eq (by ring)) hB
    have hs := extraCheck_sound z _ _ _ _ hc
    exact_mod_cast hs
  · exact (complexExtra_le_euclidean _).trans (euclidean_le_rootNat z)

/-- The complete-graph two-component bound of `graphBound`, in naturals. -/
def graphNat (num den : ℕ) (E : Fin 2 → ℕ) : ℕ :=
  let S := E 0+E 1
  let G := 2*(E 0*E 1)
  let R := sqrtFast S
  let F := 2*den*S^2
  let L := num*G
  let B := (R*(F-L)+F-1)/F
  if 0<den ∧ 0<F ∧ L≤F ∧ S≤R^2 ∧ R*(F-L)≤F*B then B else R

theorem graphCheck_of_nat (z : Fin 2 → GI) (num den R L F B : ℕ)
    (hd : 0<den) (hF : 0<F) (hL : L≤F) (hS : energyNat (z 0)+energyNat (z 1)≤R^2)
    (hcorr : 2*den*L*(energyNat (z 0)+energyNat (z 1))^2≤
      num*F*(2*(energyNat (z 0)*energyNat (z 1))))
    (hB : R*(F-L)≤F*B) :
    graphCheck mask (num:ℤ) (den:ℤ) z (R:ℤ) (L:ℤ) (F:ℤ) (B:ℤ)=true := by
  simp only [graphCheck,decide_eq_true_eq,totalEnergy_two,graphSum_two]
  refine ⟨by exact_mod_cast hd,by exact_mod_cast hF,by positivity,by positivity,
    by exact_mod_cast hL,by exact_mod_cast hS,by exact_mod_cast hcorr,?_⟩
  rw [←Nat.cast_sub hL]
  exact_mod_cast hB

theorem graphNat_sound (num den : ℕ) (z : Fin 2 → GI) :
    complexSurrogate completeKernel ((num:ℝ)/(den:ℝ)) (fun i => (z i).toC)≤
      ((graphNat num den (fun i => energyNat (z i)):ℕ):ℝ) := by
  have hk : admissible (kernel mask) := by rw [kernel_mask]; exact admissible_completeKernel
  unfold graphNat
  dsimp only
  split_ifs with h
  · obtain ⟨hd,hF,hL,hS,hB⟩ := h
    have hc := graphCheck_of_nat z num den _ _ _ _ hd hF hL hS (le_of_eq (by ring)) hB
    have hs := graphCheck_sound mask (num:ℤ) (den:ℤ) z _ _ _ _ hc
    rw [kernel_mask] at hs
    simp only [Int.cast_natCast] at hs
    exact hs
  · have h0 := (complexSurrogate_le_euclidean hk
      (by positivity : (0:ℝ)≤(num:ℝ)/(den:ℝ)) _).trans (euclidean_le_rootNat z)
    rw [kernel_mask] at h0
    exact h0

/-- The natural-number sample bound of each Table D model. -/
def natBound : Model → (Fin 2 → ℕ) → ℕ
  | .order2 => rootNat
  | .orders3to5 => graphNat 1 5
  | .order6up => extraNat

theorem natBound_sound (m : Model) (z : Fin 2 → GI) :
    (sampleNorm m).complex (fun i => (z i).toC)≤
      ((natBound m (fun i => energyNat (z i)):ℕ):ℝ) := by
  cases m
  · exact ((sampleNorm .order2).complex_le_euclidean _).trans (euclidean_le_rootNat z)
  · have h := graphNat_sound 1 5 z
    simpa only [sampleNorm,natBound,graphMagnitudeNorm,MagnitudeNorm.complex,
      complexSurrogate,Nat.cast_one,Nat.cast_ofNat] using h
  · exact extraNat_sound z

end Erdos513.SurrogateNatBounds
