/- Actual Fourier dual bounds for the Section 8 residue-component surrogates.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.SurrogateNormsCyclicCaps
import Erdos513.MixedArithmeticFiber

namespace Erdos513.SurrogateFourierDuality
open Complex MeasureTheory SurrogateNorms SurrogateCoefficientMean
open MixedCyclicSynthesis MixedSeparatedFiber MixedSeparatedIntegral MixedArithmeticMean
open scoped Real BigOperators
noncomputable section
set_option maxHeartbeats 800000

variable {ι : Type*} [Fintype ι] {M D : ℕ} [NeZero D]

def scalar (p : Coefficients ι M) (r : ι → ℤ) (θ : ℝ) : ℂ :=
  ∑ i,∑ n : Fin M,p (i,n)*Fejer.character (r i+(D:ℤ)*(n.val:ℤ)) θ

theorem continuous_scalar (p : Coefficients ι M) (r : ι → ℤ) :
    Continuous (scalar (D:=D) p r) :=
  continuous_finsetSum _ (fun _ _ => continuous_finsetSum _
    (fun _ _ => continuous_const.mul (Fejer.continuous_character _)))

theorem periodic_scalar (p : Coefficients ι M) (r : ι → ℤ) :
    Function.Periodic (scalar (D:=D) p r) (2*π) := by
  intro θ
  simp only [scalar,Fejer.periodic_character _ θ]

theorem character_dilate (n : ℤ) (θ : ℝ) :
    Fejer.character ((D:ℤ)*n) θ=Fejer.character n ((D:ℝ)*θ) := by
  unfold Fejer.character
  congr 1
  push_cast
  ring

theorem scalar_components (p : Coefficients ι M) (r : ι → ℤ) (θ : ℝ) :
    scalar (D:=D) p r θ=∑ i,Fejer.character (r i) θ*SurrogateCoefficientMean.evaluate p ((D:ℝ)*θ) i := by
  simp only [scalar,SurrogateCoefficientMean.evaluate,PlateauFourier.polynomial,
    Fejer.character_add,character_dilate,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem scalar_shift (p : Coefficients ι M) (r : ι → ℤ) (θ : ℝ) (j : ZMod D) :
    scalar (D:=D) p r (θ+fiberShift j)=
      SurrogateGrid.discretePolynomial
        (fun i => Fejer.character (r i) θ*SurrogateCoefficientMean.evaluate p ((D:ℝ)*θ) i)
        (fun i => (r i:ZMod D)) j := by
  simp only [scalar,character_shift,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_self,zero_mul,add_zero,SurrogateGrid.discretePolynomial,
    SurrogateCoefficientMean.evaluate,PlateauFourier.polynomial,Finset.mul_sum,Finset.sum_mul,
    Fejer.character_add,character_dilate]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro n _
  ring

def CyclicCap (F : MagnitudeNorm ι) (r : ι → ℤ) : Prop :=
  ∀ z : ι → ℂ,(∑ j : ZMod D,(D:ℝ)⁻¹*
    ‖SurrogateGrid.discretePolynomial z (fun i => (r i:ZMod D)) j‖)≤F.complex z

theorem fiber_le (F : MagnitudeNorm ι) (p : Coefficients ι M) (r : ι → ℤ)
    (hcyclic : CyclicCap (D:=D) F r) (θ : ℝ) :
    meanAbs (fun j : ZMod D => scalar (D:=D) p r (θ+fiberShift j))≤
      F.complex (SurrogateCoefficientMean.evaluate p ((D:ℝ)*θ)) := by
  have h := hcyclic (fun i => Fejer.character (r i) θ*SurrogateCoefficientMean.evaluate p ((D:ℝ)*θ) i)
  rw [F.complex_phase _ _ (fun i => Fejer.norm_character _ _)] at h
  simpa only [meanAbs,Finset.mul_sum,scalar_shift] using h

/-- The finite cyclic majorant bounds the true scalar test's circle mean. -/
theorem l1_scalar_le (F : MagnitudeNorm ι) (p : Coefficients ι M) (r : ι → ℤ)
    (hcyclic : CyclicCap (D:=D) F r) :
    Mt51a.l1 (scalar (D:=D) p r)≤SurrogateCoefficientMean.value F p := by
  let g : ℝ → ℝ := fun θ => F.complex (SurrogateCoefficientMean.evaluate p θ)
  have hg : Continuous g := F.continuous_complex.comp (SurrogateCoefficientMean.continuous_evaluate p)
  have hp : Function.Periodic g (2*π) := by
    intro θ
    change F.complex (SurrogateCoefficientMean.evaluate p (θ+2*π))=F.complex (SurrogateCoefficientMean.evaluate p θ)
    congr 1
    funext i
    simp only [SurrogateCoefficientMean.evaluate,PlateauFourier.polynomial,Fejer.periodic_character _ θ]
  have h := average_mono (continuous_fiberMean (D:=D) (continuous_scalar p r))
    (hg.comp (continuous_const.mul continuous_id)) (fiber_le F p r hcyclic)
  change (2*π)⁻¹*(∫ θ in (0:ℝ)..2*π,
    meanAbs (fun j : ZMod D => scalar (D:=D) p r (θ+fiberShift j)))≤
      average (fun θ => g ((D:ℝ)*θ)) at h
  rw [fiberMean_integral (continuous_scalar p r) (periodic_scalar p r),
    MixedArithmeticFiber.average_mul_nat hg hp D (Nat.pos_of_ne_zero (NeZero.ne D))] at h
  exact h

theorem re_pairing_fintype {α : Type*} [Fintype α] {G : ℝ → ℂ}
    (hG : Continuous G) {C : ℝ} (hcap : ∀ θ,‖G θ‖≤C) (freq : α → ℤ) (c : α → ℂ) :
    (∑ a,PlateauFourier.coeff G (freq a)*star (c a)).re≤
      C*Mt51a.l1 (fun θ => ∑ a,c a*Fejer.character (freq a) θ) := by
  classical
  let e := (Fintype.equivFin α).symm
  have h := MixedFourier.re_pairing_le hG hcap (fun a => freq (e a)) (fun a => c (e a))
  have hs := e.sum_comp (fun a => PlateauFourier.coeff G (freq a)*star (c a))
  have hp : MixedFourier.polynomial (fun a => freq (e a)) (fun a => c (e a))=
      (fun θ => ∑ a,c a*Fejer.character (freq a) θ) := by
    funext θ
    exact e.sum_comp (fun a => c a*Fejer.character (freq a) θ)
  change (∑ a,PlateauFourier.coeff G (freq (e a))*star (c (e a))).re≤_ at h
  rw [hs,hp] at h
  exact h

/-- The genuine knotwise analytic inequality consumed by transported rows. -/
theorem re_pairing_le (F : MagnitudeNorm ι) (p : Coefficients ι M) (r : ι → ℤ)
    (hcyclic : CyclicCap (D:=D) F r) {G : ℝ → ℂ} (hG : Continuous G)
    {C : ℝ} (hcap : ∀ θ,‖G θ‖≤C) :
    (∑ i,∑ n : Fin M,star (p (i,n))*PlateauFourier.coeff G (r i+(D:ℤ)*(n.val:ℤ))).re≤
      C*SurrogateCoefficientMean.value F p := by
  have h := re_pairing_fintype hG hcap
    (fun a : ι × Fin M => r a.1+(D:ℤ)*(a.2.val:ℤ)) (fun a => p a)
  simp only [Fintype.sum_prod_type] at h
  have hC : 0≤C := (norm_nonneg (G 0)).trans (hcap 0)
  have hs : (∑ i,∑ n : Fin M,star (p (i,n))*PlateauFourier.coeff G (r i+(D:ℤ)*(n.val:ℤ)))=
      ∑ i,∑ n : Fin M,PlateauFourier.coeff G (r i+(D:ℤ)*(n.val:ℤ))*star (p (i,n)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hs]
  exact h.trans (mul_le_mul_of_nonneg_left (l1_scalar_le F p r hcyclic) hC)

end
end Erdos513.SurrogateFourierDuality
