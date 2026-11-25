/-
Global gap reduction with the separated comparison and logarithmic plateau
length bound discharged. The arithmetic-residue comparison and S/D local
exclusions remain explicit hypotheses; this is not the sharp upper bound.
Original argument: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.MixedPlateauLength
import Erdos513.MixedSeparatedCertificate

namespace Erdos513.MixedGapReductionVerified
open Filter MixedTransport IncreasingGapReduction
noncomputable section

theorem increasing_impossible (harith : ArithmeticTestComparison)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : Knots f)
    (hcofinal : Tendsto a.radius atTop atTop) (K : ℕ)
    (hstrict : ∀ k,K≤k → a.gap k<a.gap (k+1))
    {C : ℝ} (hC : C<85459/50000)
    (hcap : ∀ j,Mt51a.maxModulus f (a.radius j)≤C*Mt51a.maxTerm f (a.radius j)) : False := by
  apply IncreasingGapReduction.increasing_impossible
    MixedSeparatedCertificate.separated_integral_comparison harith hf a K hstrict
    (fun j => (hcap j).trans (mul_le_mul_of_nonneg_right hC.le
      (Mt51a.maxTerm_nonneg hf (a.radius_pos j))))
  exact MixedPlateauLength.reciprocal_nonsummable hf a hcofinal K hstrict hC hcap

theorem eventually_constant_gap (harith : ArithmeticTestComparison)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : Knots f)
    (hcofinal : Tendsto a.radius atTop atTop) (K : ℕ)
    (hpeak : NoLatePeak a.gap K) (hflat : NoLateFlatDrop a.gap K)
    (hrise : NoLateRiseFlat a.gap K)
    {C : ℝ} (hC : C<85459/50000)
    (hcap : ∀ j,Mt51a.maxModulus f (a.radius j)≤C*Mt51a.maxTerm f (a.radius j)) :
    ∃ M,K≤M ∧ ∀ j,a.gap (M+j)=a.gap M := by
  obtain ⟨M,hM,hconst|hstrict⟩ := eventually_constant_or_strictlyIncreasing hpeak hflat hrise
  · exact ⟨M,hM,hconst⟩
  · exfalso
    apply increasing_impossible harith hf a hcofinal M ?_ hC hcap
    intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    simpa only [Nat.add_assoc] using hstrict (Nat.lt_succ_self j)

/-- The actual capped bilateral model, still conditional on precisely the
arithmetic comparison and three local gap exclusions. The cap C is unchanged. -/
theorem bilateral_of_gap_comparisons (harith : ArithmeticTestComparison)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : Knots f)
    (hcofinal : Tendsto a.radius atTop atTop) (K : ℕ)
    (hpeak : NoLatePeak a.gap K) (hflat : NoLateFlatDrop a.gap K)
    (hrise : NoLateRiseFlat a.gap K)
    {C : ℝ} (hC : C<85459/50000) (hC3 : C^2<3)
    (hcap : ∀ j,Mt51a.maxModulus f (a.radius j)≤C*Mt51a.maxTerm f (a.radius j)) :
    ∃ w : CurvatureProfiles.Curvatures, CurvatureProfiles.boundedBy w (Real.sqrt (C^2-2)) ∧
      ∀ k x, ‖CurvatureProfiles.profile w k x‖≤C := by
  obtain ⟨M,hM,heq⟩ := eventually_constant_gap harith hf a hcofinal K hpeak hflat hrise hC hcap
  apply LongArithmeticRuns.exists_bilateral_of_constant_exposed_gap hf hC3 a.radius a.index M
    (a.gap M) (a.gap_pos M)
  · intro j hj
    have hg : a.gap j=a.gap M := by simpa only [Nat.add_sub_of_le hj] using heq (j-M)
    have hidx : a.index j+a.gap j=a.index (j+1) :=
      Nat.add_sub_of_le (a.index_mono (Nat.lt_succ_self j)).le
    simpa only [hg] using hidx.symm
  · intro j hj
    exact ⟨a.radius_pos j,a.lower_active j,a.upper_active j,hcap j⟩

end
end Erdos513.MixedGapReductionVerified
