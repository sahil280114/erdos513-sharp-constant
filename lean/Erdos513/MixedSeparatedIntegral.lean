/- Integrated root-of-unity bound for the separated Section 7 test.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedSeparatedFiber
import Erdos513.MixedBlockExclusion

namespace Erdos513.MixedSeparatedIntegral

open Complex MeasureTheory intervalIntegral MixedFourier MixedTest MixedTransport
open MixedCyclicSynthesis MixedGapResidues MixedSeparatedFiber
open scoped Real BigOperators
noncomputable section

def majorant (S : ℝ) (θ : ℝ) : ℂ :=
  (Real.sqrt (‖central (Fejer.character 1 θ)‖^2+2*S/9):ℂ)

def integralBound (S : ℝ) : ℝ := Mt51a.l1 (majorant S)

theorem norm_majorant (S θ : ℝ) :
    ‖majorant S θ‖=Real.sqrt (‖central (Fejer.character 1 θ)‖^2+2*S/9) := by
  rw [majorant,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem continuous_majorant (S : ℝ) : Continuous (majorant S) := by
  have hchar := Fejer.continuous_character 1
  unfold majorant central
  fun_prop

theorem periodic_majorant (S : ℝ) : Function.Periodic (majorant S) (2*π) := by
  intro θ
  simp only [majorant,Fejer.periodic_character _ θ]

theorem periodic_test (P D R : ℕ) (x y : ℝ) (A B C : ℂ) :
    Function.Periodic (test P D R x y A B C) (2*π) :=
  periodic_polynomial _ _

variable {D : ℕ} [NeZero D]

theorem continuous_fiberMean {T : ℝ → ℂ} (hT : Continuous T) :
    Continuous (fun θ => meanAbs (fun j : ZMod D => T (θ+fiberShift j))) := by
  unfold meanAbs
  exact continuous_const.mul (continuous_finsetSum _ (fun j _ =>
    (hT.comp (continuous_id.add continuous_const)).norm))

theorem fiberMean_integral {T : ℝ → ℂ} (hT : Continuous T)
    (hp : Function.Periodic T (2*π)) :
    (2*π)⁻¹*(∫ θ in (0:ℝ)..2*π, meanAbs (fun j : ZMod D => T (θ+fiberShift j)))=
      Mt51a.l1 T := by
  have hshift (j : ZMod D) : Mt51a.l1 (fun θ => T (θ+fiberShift j))=Mt51a.l1 T := by
    simpa only [sub_neg_eq_add] using Mt51a.l1_comp_sub hp (-fiberShift j)
  have hi (j : ZMod D) : IntervalIntegrable (fun θ => ‖T (θ+fiberShift j)‖) volume 0 (2*π) :=
    ((hT.comp (continuous_id.add continuous_const)).norm).intervalIntegrable _ _
  calc
    _ = (D:ℝ)⁻¹*∑ j : ZMod D, Mt51a.l1 (fun θ => T (θ+fiberShift j)) := by
      simp only [meanAbs,Mt51a.l1,intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_finsetSum (fun j _ => hi j)]
      rw [←Finset.mul_sum]
      ring
    _ = _ := by simp only [hshift,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
                rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast NeZero.ne D),one_mul]

theorem character_scaled_rotated (A : ℂ) (α θ : ℝ) (hα : Fejer.character 1 α=A) :
    Fejer.character 1 ((D:ℝ)*θ+α)=A*Fejer.character (D:ℤ) θ := by
  rw [←hα]
  unfold Fejer.character
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem majorant_rotated_integral (S α : ℝ) :
    Mt51a.l1 (fun θ => majorant S ((D:ℝ)*θ+α))=integralBound S := by
  have hp : Function.Periodic (fun θ => majorant S (θ+α)) (2*π) := by
    intro θ
    simpa only [add_assoc,add_comm,add_left_comm] using periodic_majorant S (θ+α)
  calc
    _ = Mt51a.l1 (fun θ => majorant S (θ+α)) :=
      Mt51a.l1_comp_mul hp ((continuous_majorant S).comp (continuous_id.add continuous_const))
        D (Nat.one_le_iff_ne_zero.mpr (NeZero.ne D))
    _ = integralBound S := by
      simpa only [sub_neg_eq_add,integralBound] using Mt51a.l1_comp_sub (periodic_majorant S) (-α)

/-- The mean norm of the actual eight-term test is at most the one-variable
integral `I(x²+y²)` used by the source's 256 exact separated-fiber checks. -/
theorem l1_test_le_integralBound (P R : ℕ) (x y : ℝ) (A B C : ℂ)
    (hsep : Separated P D R) (hA : ‖A‖=1) (hB : ‖B‖=1) (hC : ‖C‖=1) :
    Mt51a.l1 (test P D R x y A B C)≤ integralBound (x^2+y^2) := by
  obtain ⟨α,hα⟩ := PlateauGauges.exists_character_angle hA
  calc
    _ = (2*π)⁻¹*∫ θ in (0:ℝ)..2*π,
        meanAbs (fun j : ZMod D => test P D R x y A B C (θ+fiberShift j)) :=
      (fiberMean_integral (continuous_test P D R x y A B C) (periodic_test P D R x y A B C)).symm
    _ ≤ (2*π)⁻¹*∫ θ in (0:ℝ)..2*π,
        ‖majorant (x^2+y^2) ((D:ℝ)*θ+α)‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply intervalIntegral.integral_mono_on (by positivity)
        ((continuous_fiberMean (continuous_test P D R x y A B C)).intervalIntegrable _ _)
        (((continuous_majorant (x^2+y^2)).comp (continuous_const.mul continuous_id |>.add continuous_const)).norm.intervalIntegrable _ _)
      intro θ _
      change meanAbs (fun j : ZMod D => test P D R x y A B C (θ+fiberShift j))≤
        ‖majorant (x^2+y^2) ((D:ℝ)*θ+α)‖
      rw [norm_majorant,character_scaled_rotated A α θ hα]
      exact fiber_mean_le P R x y A B C θ hsep hA hB hC
    _ = _ := majorant_rotated_integral (x^2+y^2) α

/-- Exact mathematical endpoint required from the separated quadrature
certificate. Its argument is the genuine angular integral, not a formal
uninterpreted upper bound. -/
def SeparatedIntegralComparison : Prop :=
  ∀ S ∈ Set.Icc (0:ℝ) 1, (43/25)*integralBound S<2+S/3

theorem separated_margin (hnum : SeparatedIntegralComparison)
    (P R : ℕ) (x y : ℝ) (A B C : ℂ)
    (hsep : Separated P D R) (hA : ‖A‖=1) (hB : ‖B‖=1) (hC : ‖C‖=1)
    (hball : x^2+y^2≤1) :
    (12/7)*Mt51a.l1 (test P D R x y A B C)≤numerator x y := by
  have hI := l1_test_le_integralBound P R x y A B C hsep hA hB hC
  have hN := hnum (x^2+y^2) ⟨add_nonneg (sq_nonneg x) (sq_nonneg y),hball⟩
  have hL := Analytic.l1_nonneg (test P D R x y A B C)
  unfold numerator
  calc
    _ ≤ (43/25)*Mt51a.l1 (test P D R x y A B C) :=
      mul_le_mul_of_nonneg_right (by norm_num) hL
    _ ≤ (43/25)*integralBound (x^2+y^2) := mul_le_mul_of_nonneg_left hI (by norm_num)
    _ ≤ _ := hN.le

theorem separated_knot_margin (hnum : SeparatedIntegralComparison)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : Knots f) (k : ℕ)
    (hcap : Mt51a.maxModulus f (a.radius (k+1))≤
      (85459/50000)*Mt51a.maxTerm f (a.radius (k+1)))
    (hsep : Separated (a.gap k) (a.gap (k+1)) (a.gap (k+2))) :
    (12/7)*Mt51a.l1 (knotTest a k)≤knotNumerator a k := by
  let : NeZero (a.gap (k+1)) := ⟨(a.gap_pos (k+1)).ne'⟩
  exact separated_margin hnum _ _ _ _ _ _ _ hsep (a.norm_phase _) (a.norm_phase _) (a.norm_phase _)
    (MixedBlockExclusion.parameters_in_unit_ball hf a k hcap).2.2

end
end Erdos513.MixedSeparatedIntegral
