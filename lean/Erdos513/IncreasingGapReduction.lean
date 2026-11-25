/- The increasing-gap contradiction and stable arithmetic branch.
Sections 5/7, Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
The local numerical comparisons and the reflected plateau-length bound are
explicit premises until their separate production endpoints are imported.
Prepared with AI assistance. -/
import Erdos513.MixedSeparatedIntegral
import Erdos513.ExposedSequence
import Erdos513.LongArithmeticRuns

namespace Erdos513.IncreasingGapReduction

open Complex Filter MixedTransport MixedTest MixedGapResidues
open MixedSeparatedIntegral MixedBlockExclusion
noncomputable section

/-- Exact remaining local comparison in the arithmetic-residue exception.
Its test is the actual explicit eight-term polynomial. -/
def ArithmeticTestComparison : Prop :=
  ∀ (P D R : ℕ) (x y : ℝ) (A B C : ℂ),
    0<P → P<D → D<R → P+R=2*D → 2048≤D/Nat.gcd D P →
    0≤x → 0≤y → x^2+y^2≤1 → ‖A‖=1 → ‖B‖=1 → ‖C‖=1 →
    (12/7)*Mt51a.l1 (test P D R x y A B C)≤numerator x y

theorem mixed_knot_margin (hsep : SeparatedIntegralComparison) (harith : ArithmeticTestComparison)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : Knots f) (k : ℕ)
    (hcap : Mt51a.maxModulus f (a.radius (k+1))≤
      (85459/50000)*Mt51a.maxTerm f (a.radius (k+1)))
    (hPD : a.gap k<a.gap (k+1)) (hDR : a.gap (k+1)<a.gap (k+2))
    (hleft : (a.gap (k+1):ℝ)≤(1+1/10000)*(a.gap k:ℝ))
    (hright : (a.gap (k+2):ℝ)≤(1+1/10000)*(a.gap (k+1):ℝ)) :
    (12/7)*Mt51a.l1 (knotTest a k)≤knotNumerator a k := by
  have hl : 10000*a.gap (k+1)≤10001*a.gap k := by
    exact_mod_cast (show (10000:ℝ)*a.gap (k+1)≤10001*a.gap k by linarith)
  have hr : 10000*a.gap (k+2)≤10001*a.gap (k+1) := by
    exact_mod_cast (show (10000:ℝ)*a.gap (k+2)≤10001*a.gap (k+1) by linarith)
  rcases dichotomy (a.gap_pos k) hPD hDR hl hr with hs | ⟨he,ho⟩
  · exact separated_knot_margin hsep hf a k hcap hs
  · have hb := parameters_in_unit_ball hf a k hcap
    exact harith _ _ _ _ _ _ _ _ (a.gap_pos k) hPD hDR he (by omega)
      hb.1.le hb.2.1.le hb.2.2 (a.norm_phase _) (a.norm_phase _) (a.norm_phase _)

/-- Actual Fourier pairings exclude every eventually strictly increasing
gap sequence with a divergent reciprocal-gap series. The only local analytic
inputs are the two Section 7 test comparisons. -/
theorem increasing_impossible (hsep : SeparatedIntegralComparison) (harith : ArithmeticTestComparison)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : Knots f) (K : ℕ)
    (hstrict : ∀ k, K≤k → a.gap k<a.gap (k+1))
    (hcap : ∀ j, Mt51a.maxModulus f (a.radius j)≤
      (85459/50000)*Mt51a.maxTerm f (a.radius j))
    (hdiv : ¬Summable (fun j => 1/(a.gap j:ℝ))) : False := by
  have hmono : Monotone (fun j => (a.gap (j+K):ℝ)) := by
    apply (strictMono_nat_of_lt_succ (fun j => ?_)).monotone
    have hstep : a.gap (j+K)<a.gap ((j+1)+K) := by
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using (hstrict (j+K) (by omega))
    exact_mod_cast hstep
  obtain ⟨b,hb,hblock⟩ := nonsummable_reciprocal_nearEqual_blocks_of_monotone_tail
    K hmono (fun j => Nat.cast_pos.mpr (a.gap_pos j)) hdiv
    (by norm_num : (1:ℝ)<1+1/10000) (by norm_num : 0<225) K
  apply impossible_224_actual hf a b (fun k _ => hcap (b+k+1))
  intro k hk
  apply mixed_knot_margin hsep harith hf a (b+k) (hcap (b+k+1))
    (hstrict (b+k) (by omega)) (by simpa only [Nat.add_assoc] using hstrict (b+k+1) (by omega))
  · simpa only [Nat.add_assoc] using hblock k (by omega)
  · simpa only [Nat.add_assoc] using hblock (k+1) (by omega)

/-- A uniform bound on gap times logarithmic plateau length produces the
divergent reciprocal series directly from actual cofinal knot radii. -/
theorem reciprocal_nonsummable_of_length_bound {f : ℂ → ℂ} (a : Knots f)
    (hcofinal : Tendsto a.radius atTop atTop) (K : ℕ) {B : ℝ}
    (hbound : ∀ j, K≤j → (a.gap j:ℝ)*(Real.log (a.radius (j+1))-Real.log (a.radius j))≤B) :
    ¬Summable (fun j => 1/(a.gap j:ℝ)) := by
  have hfull := Analytic.nonsummable_log_plateau_lengths a.radius_pos a.radius_mono hcofinal
  have htail : ¬Summable (fun j => Real.log (a.radius (j+K+1))-Real.log (a.radius (j+K))) := by
    intro hs
    exact hfull ((summable_nat_add_iff K).1 hs)
  have hrec := nonsummable_reciprocal_of_plateau_bound
    (fun j => Nat.cast_pos.mpr (a.gap_pos (j+K)))
    (fun j => (Analytic.log_plateau_length_pos a.radius_pos a.radius_mono (j+K)).le)
    htail (fun j => hbound (j+K) (by omega))
  intro hs
  exact hrec ((summable_nat_add_iff K).2 hs)

/-- The discrete peak/drop classification and the actual mixed-test
contradiction leave only an eventually constant exposed gap. -/
theorem eventually_constant_gap (hsep : SeparatedIntegralComparison) (harith : ArithmeticTestComparison)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : Knots f)
    (hcofinal : Tendsto a.radius atTop atTop) (K : ℕ)
    (hpeak : NoLatePeak a.gap K) (hflat : NoLateFlatDrop a.gap K)
    (hrise : NoLateRiseFlat a.gap K)
    (hcap : ∀ j, Mt51a.maxModulus f (a.radius j)≤
      (85459/50000)*Mt51a.maxTerm f (a.radius j))
    {B : ℝ} (hbound : ∀ j, K≤j →
      (a.gap j:ℝ)*(Real.log (a.radius (j+1))-Real.log (a.radius j))≤B) :
    ∃ M, K≤M ∧ ∀ j, a.gap (M+j)=a.gap M := by
  obtain ⟨M,hM,hconst|hstrict⟩ := eventually_constant_or_strictlyIncreasing hpeak hflat hrise
  · exact ⟨M,hM,hconst⟩
  · exfalso
    apply increasing_impossible hsep harith hf a M ?_ hcap
      (reciprocal_nonsummable_of_length_bound a hcofinal K hbound)
    intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    simpa only [Nat.add_assoc] using hstrict (Nat.lt_succ_self j)

/-- The stable-gap conclusion supplies the actual long arithmetic runs and
therefore the capped bilateral model used by the Section 11 branch. -/
theorem bilateral_of_gap_comparisons (hsep : SeparatedIntegralComparison) (harith : ArithmeticTestComparison)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : Knots f)
    (hcofinal : Tendsto a.radius atTop atTop) (K : ℕ)
    (hpeak : NoLatePeak a.gap K) (hflat : NoLateFlatDrop a.gap K)
    (hrise : NoLateRiseFlat a.gap K) {C : ℝ} (hC : C≤85459/50000) (hC3 : C^2<3)
    (hcap : ∀ j, Mt51a.maxModulus f (a.radius j)≤C*Mt51a.maxTerm f (a.radius j))
    {B : ℝ} (hbound : ∀ j, K≤j →
      (a.gap j:ℝ)*(Real.log (a.radius (j+1))-Real.log (a.radius j))≤B) :
    ∃ w : CurvatureProfiles.Curvatures, CurvatureProfiles.boundedBy w (Real.sqrt (C^2-2)) ∧
      ∀ k x, ‖CurvatureProfiles.profile w k x‖≤C := by
  have hcap0 (j : ℕ) : Mt51a.maxModulus f (a.radius j)≤
      (85459/50000)*Mt51a.maxTerm f (a.radius j) :=
    (hcap j).trans (mul_le_mul_of_nonneg_right hC
      (Mt51a.maxTerm_nonneg hf (a.radius_pos j)))
  obtain ⟨M,hM,heq⟩ := eventually_constant_gap hsep harith hf a hcofinal K hpeak hflat hrise hcap0 hbound
  apply LongArithmeticRuns.exists_bilateral_of_constant_exposed_gap hf hC3 a.radius a.index M
    (a.gap M) (a.gap_pos M)
  · intro j hj
    have hg : a.gap j=a.gap M := by simpa only [Nat.add_sub_of_le hj] using heq (j-M)
    have hidx : a.index j+a.gap j=a.index (j+1) := by
      unfold Knots.gap
      exact Nat.add_sub_of_le (a.index_mono (Nat.lt_succ_self j)).le
    simpa only [hg] using hidx.symm
  · intro j hj
    exact ⟨a.radius_pos j,a.lower_active j,a.upper_active j,hcap j⟩

end
end Erdos513.IncreasingGapReduction
