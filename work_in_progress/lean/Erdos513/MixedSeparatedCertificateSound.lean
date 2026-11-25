/- Soundness of the finite rational Section 7 separated-fiber certificate.
The bound is on the actual angular integral. Prepared with AI assistance. -/
import Erdos513.MixedSeparatedCertificateRoots

namespace Erdos513.MixedSeparatedCertificate

open SurrogateSamples MixedEuclideanQuadrature SurrogateCoefficientMean
open MixedSeparatedIntegral
open scoped BigOperators

def upper (q : ℚ) (U : ZMod 64 → ℚ) : ℚ :=
  (∑ k, U k)/64+(8/3+q)*rootError+((44/7:ℚ)/64)^2*(17/10)/12

theorem sample_zero (q : ℚ) (k : ZMod 64) :
    sampleFromRoots (separatedCoefficients q) roots k 0=
      sampleFromRoots (separatedCoefficients 0) roots k 0 := rfl

theorem sample_one (q : ℚ) (k : ZMod 64) :
    sampleFromRoots (separatedCoefficients q) roots k 1=(q,0) := by
  simp [sampleFromRoots,separatedCoefficients,Fin.sum_univ_succ,pointMul,roots_zero]

theorem sample_energy (q : ℚ) (k : ZMod 64) :
    totalEnergy (sampleFromRoots (separatedCoefficients q) roots k)=
      centralEnergy k+q^2 := by
  rw [totalEnergy,Fin.sum_univ_two,sample_zero,sample_one,←central_energy_checked]
  simp [pointEnergy]

theorem sample_error (q : ℚ) (hq : 0 ≤ q) (k : ZMod 64) :
    sampleErrorFromRoots (separatedCoefficients q) (fun _ => rootError) k=
      (8/3+q)*rootError := by
  norm_num [sampleErrorFromRoots,separatedCoefficients,pointL1,Fin.sum_univ_succ,
    abs_of_nonneg hq]
  ring

theorem mean_bound_eq_upper (q : ℚ) (hq : 0 ≤ q) (U : ZMod 64 → ℚ) :
    meanBoundFromRoots (separatedCoefficients q) (fun _ => rootError) U (17/10)=
      upper q U := by
  simp only [meanBoundFromRoots,sample_error q hq,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,upper]
  norm_num
  ring

theorem value_le_upper (q : ℚ) (hq : 0 ≤ q) (U : ZMod 64 → ℚ)
    (hU : ∀ k, 0 ≤ U k ∧ centralEnergy k+q^2 ≤ (U k)^2) :
    value (euclideanMagnitudeNorm (Fin 2)) (coefficientVector (separatedCoefficients q)) ≤
      (upper q U:ℝ) := by
  rw [←mean_bound_eq_upper q hq U]
  apply rational_mean_bound_from_roots (euclideanMagnitudeNorm (Fin 2))
    (separatedCoefficients q) 30 48 (by norm_num) phase_checked roots
    (fun _ => rootError) U separatedShift (17/10) roots_checked errors_checked
  · intro k
    exact euclidean_sample_le _ _ (hU k).1 (by rw [sample_energy]; exact (hU k).2)
  · norm_num
  · rw [separated_moment]; norm_num

def BinCertificate (j : ℕ) : Prop :=
  ∃ q : ℚ, 2*((j:ℝ)+1)/(256*9) ≤ (q:ℝ)^2 ∧
    (43/25)*value (euclideanMagnitudeNorm (Fin 2))
      (coefficientVector (separatedCoefficients q)) < 2+(j:ℝ)/768

theorem bin_certificate_of_checks (j : ℕ) (q : ℚ) (U : ZMod 64 → ℚ)
    (hq : 0 ≤ q) (hroot : 2*((j+1:ℕ):ℚ)/(256*9) ≤ q^2)
    (hU : ∀ k, 0 ≤ U k ∧ centralEnergy k+q^2 ≤ (U k)^2)
    (hmargin : (43/25:ℚ)*upper q U < 2+(j:ℚ)/768) : BinCertificate j := by
  refine ⟨q,?_,?_⟩
  · have h := (Rat.cast_le (K:=ℝ)).mpr hroot
    norm_num only [Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
      Rat.cast_ofNat,Nat.cast_add,Nat.cast_one] at h
    convert h using 1 <;> norm_num
  · have hv := mul_le_mul_of_nonneg_left (value_le_upper q hq U hU)
      (by norm_num : (0:ℝ) ≤ 43/25)
    have h := (Rat.cast_lt (K:=ℝ)).mpr hmargin
    norm_num only [Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,
      Rat.cast_ofNat] at h
    exact hv.trans_lt h

theorem comparison_of_bins (hbins : ∀ j : Fin 256, BinCertificate j.val) :
    SeparatedIntegralComparison := by
  intro S hS
  obtain ⟨j,hlo,hhi⟩ := bin_cover S hS
  obtain ⟨q,hq,hval⟩ := hbins j
  have hqS : 2*S/9 ≤ (q:ℝ)^2 := by linarith
  have hI := mul_le_mul_of_nonneg_left (integralBound_le_value S q hqS)
    (by norm_num : (0:ℝ) ≤ 43/25)
  exact (hI.trans_lt hval).trans_le (by linarith)

end Erdos513.MixedSeparatedCertificate
