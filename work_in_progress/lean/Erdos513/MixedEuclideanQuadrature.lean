/- Euclidean angular quadrature for the two Section 7 norm comparisons.
Original mathematical source: Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1. Alternative exact certificate implementation
prepared with AI assistance. -/
import Erdos513.SurrogateNormsRationalGrid
import Erdos513.MixedSeparatedIntegral

namespace Erdos513.MixedEuclideanQuadrature

open Complex MeasureTheory intervalIntegral SurrogateNorms SurrogateSamples
open SurrogateCoefficientMean MixedSeparatedFiber MixedSeparatedIntegral
open scoped Real BigOperators

noncomputable def euclideanMagnitudeNorm (ι : Type*) [Fintype ι] : MagnitudeNorm ι :=
  graphMagnitudeNorm (A := fun _ _ => 0) (by intro i j; norm_num [admissible])
    (eta := 0) (by norm_num) (by norm_num)

theorem euclideanMagnitudeNorm_complex {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    (euclideanMagnitudeNorm ι).complex z=Real.sqrt (∑ i, ‖z i‖^2) := by
  simp [euclideanMagnitudeNorm,graphMagnitudeNorm,MagnitudeNorm.complex,surrogate,energy]

theorem euclidean_sample_le {ι : Type*} [Fintype ι] (z : ι → QPoint) (B : ℚ)
    (hB : 0 ≤ B) (henergy : totalEnergy z ≤ B^2) :
    (euclideanMagnitudeNorm ι).complex (fun i => pointValue (z i)) ≤ (B:ℝ) := by
  rw [euclideanMagnitudeNorm_complex]
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact_mod_cast hB
  · rw [←totalEnergy_cast]
    exact_mod_cast henergy

def separatedCoefficients (q : ℚ) : Fin 2 → Fin 4 → QPoint :=
  ![![(1/3,0),(1,0),(1,0),(1/3,0)],![(q,0),(0,0),(0,0),(0,0)]]

def separatedShift : Fin 2 → ℤ := ![1,0]

theorem pointValue_real (r : ℚ) : pointValue (r,0)=(r:ℂ) := by
  apply Complex.ext <;> simp [pointValue]

theorem separated_moment (q : ℚ) :
    rationalMoment (separatedCoefficients q) separatedShift=26/9 := by
  norm_num [rationalMoment,separatedCoefficients,separatedShift,pointEnergy,
    Fin.sum_univ_succ]

theorem central_mul (z : ℂ) (hz : ‖z‖=1) :
    z*central z=1/3+z+z^2+z^3/3 := by
  have hc : z*star z=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  unfold central
  calc
    _ = z*star z/3+z+z^2+z^3/3 := by ring
    _ = _ := by rw [hc]

theorem separated_evaluate_zero (q : ℚ) (θ : ℝ) :
    evaluate (coefficientVector (separatedCoefficients q)) θ 0=
      Fejer.character 1 θ*central (Fejer.character 1 θ) := by
  rw [central_mul _ (Fejer.norm_character _ _)]
  have hc2 : Fejer.character 2 θ=(Fejer.character 1 θ)^2 := by
    rw [show (2:ℤ)=1+1 by norm_num,Fejer.character_add,pow_two]
  have hc3 : Fejer.character 3 θ=(Fejer.character 1 θ)^3 := by
    calc
      _ = Fejer.character 2 θ*Fejer.character 1 θ :=
        Fejer.character_add 2 1 θ
      _ = _ := by rw [hc2]; ring
  norm_num [evaluate,coefficientVector,PlateauFourier.polynomial,
    separatedCoefficients,Fin.sum_univ_succ,pointValue_real,hc2,hc3]
  ring

theorem separated_evaluate_one (q : ℚ) (θ : ℝ) :
    evaluate (coefficientVector (separatedCoefficients q)) θ 1=(q:ℂ) := by
  norm_num [evaluate,coefficientVector,PlateauFourier.polynomial,
    separatedCoefficients,Fin.sum_univ_succ,pointValue_real]

theorem separated_value_integrand (q : ℚ) (θ : ℝ) :
    (euclideanMagnitudeNorm (Fin 2)).complex
      (evaluate (coefficientVector (separatedCoefficients q)) θ)=
    Real.sqrt (‖central (Fejer.character 1 θ)‖^2+(q:ℝ)^2) := by
  rw [euclideanMagnitudeNorm_complex,Fin.sum_univ_two,
    separated_evaluate_zero,separated_evaluate_one,norm_mul,Fejer.norm_character,one_mul]
  norm_cast
  rw [sq_abs]

theorem integralBound_le_value (S : ℝ) (q : ℚ) (hq : 2*S/9 ≤ (q:ℝ)^2) :
    integralBound S ≤ value (euclideanMagnitudeNorm (Fin 2))
      (coefficientVector (separatedCoefficients q)) := by
  unfold integralBound Mt51a.l1 value
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on (by positivity)
    ((continuous_majorant S).norm.intervalIntegrable _ _)
    (((euclideanMagnitudeNorm (Fin 2)).continuous_complex.comp
      (continuous_evaluate _)).intervalIntegrable _ _)
  intro θ _
  simp only [Function.comp_apply]
  rw [norm_majorant,separated_value_integrand]
  exact Real.sqrt_le_sqrt (add_le_add_right hq _)

theorem bin_cover (S : ℝ) (hS : S ∈ Set.Icc (0:ℝ) 1) :
    ∃ j : Fin 256, (j.val:ℝ)/256 ≤ S ∧ S ≤ ((j.val:ℝ)+1)/256 := by
  let n := ⌊256*S⌋₊
  have hlow : (n:ℝ) ≤ 256*S := Nat.floor_le (mul_nonneg (by norm_num) hS.1)
  have hupp : 256*S < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : n ≤ 256 := Nat.floor_le_of_le (by norm_num; nlinarith [hS.2])
  by_cases he : n=256
  · refine ⟨255,?_,?_⟩ <;> norm_num
    · have he' : (n:ℝ)=256 := by exact_mod_cast he
      nlinarith [hS.2]
    · exact hS.2
  · have hn' : n<256 := lt_of_le_of_ne hn he
    exact ⟨⟨n,hn'⟩,by dsimp; linarith,by dsimp; linarith⟩

end Erdos513.MixedEuclideanQuadrature
