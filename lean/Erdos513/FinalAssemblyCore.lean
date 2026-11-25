/- Final assembly of the sharp maximum-term theorem: from the three local gap
exclusions and the arithmetic-residue comparison to the complete target.
Every other ingredient is an existing verified theorem; nothing numerical is
re-proved here, and both remaining inputs are explicit named hypotheses.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.LocalKnots
import Erdos513.StrictCapKnots
import Erdos513.MixedGapReductionVerified
import Erdos513.ArithmeticLocalizationK
import Erdos513.ThetaRoot

namespace Erdos513.FinalAssembly
open Filter MixedTransport
noncomputable section

theorem toLocal_gap_zero {f : ℂ → ℂ} (a : Knots f) (n : ℕ) :
    (a.toLocal n).gap 0=a.gap n := a.toLocal_gap n 0

theorem toLocal_gap_one {f : ℂ → ℂ} (a : Knots f) (n : ℕ) :
    (a.toLocal n).gap 1=a.gap (n+1) := a.toLocal_gap n 1

theorem toLocal_gap_two {f : ℂ → ℂ} (a : Knots f) (n : ℕ) :
    (a.toLocal n).gap 2=a.gap (n+2) := a.toLocal_gap n 2

/-- Exactly what the universal reduction consumes from Sections 9--10: along
one cofinal knot sequence of a transcendental entire function with a strict
cap below `C_0`, the three forbidden gap patterns are absent from some index
on. This is implied by the three local exclusions (with `K = 0`). -/
def LateGapExclusions : Prop :=
  ∀ (f : ℂ → ℂ), Mt51a.IsTranscendentalEntire f → ∀ (a : Knots f) (C : ℝ),
    0<C → C<85459/50000 → C^2<3 → Tendsto a.radius atTop atTop →
    (∀ j,Mt51a.maxModulus f (a.radius j)≤C*Mt51a.maxTerm f (a.radius j)) →
    ∃ K,NoLatePeak a.gap K ∧ NoLateFlatDrop a.gap K ∧ NoLateRiseFlat a.gap K

/-- The local three-knot exclusions give the late exclusions from index `0`. -/
theorem lateGapExclusions_of_exclusions (hpeak : PeakExclusion) (hdrop : DropExclusion)
    (hrise : RiseFlatExclusion) : LateGapExclusions := by
  intro f hf a C _ hC _ _ hcap
  refine ⟨0,?_,?_,?_⟩
  · intro n _ h
    have hx := hpeak f hf.1 (a.toLocal n) C hC (a.toLocal_capped n hcap)
    rw [toLocal_gap_zero,toLocal_gap_one,toLocal_gap_two] at hx
    exact hx h
  · intro n _ h
    have hx := hdrop f hf.1 (a.toLocal n) ((a.toLocal_capped n hcap).mono hf.1 hC.le)
    rw [toLocal_gap_zero,toLocal_gap_one,toLocal_gap_two] at hx
    exact hx h
  · intro n _ h
    have hx := hrise f hf.1 (a.toLocal n) C hC (a.toLocal_capped n hcap)
    rw [toLocal_gap_zero,toLocal_gap_one,toLocal_gap_two] at hx
    exact hx h

/-- Step 1, the universal upper bound: every transcendental entire function
has original limit inferior at most the reciprocal critical norm. A violation
gives a strict cap `C<A` at cofinal knots, hence a bilateral model with all
profiles capped by `C`, contradicting the sharp bilateral comparison. -/
theorem lowerRatio_le_inv_activeNorm
    (harith : IncreasingGapReduction.ArithmeticTestComparison) (hgap : LateGapExclusions)
    {q t y : ℝ} (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hlo : (170917142/100000000:ℝ)<Theta.activeNorm q t)
    (hhi : Theta.activeNorm q t<(170917143/100000000:ℝ))
    {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f) :
    Analytic.lowerRatio f≤(Theta.activeNorm q t)⁻¹ := by
  by_contra hnot
  have hA : 0<Theta.activeNorm q t := lt_trans (by norm_num) hlo
  have hA3 : Theta.activeNorm q t<Real.sqrt 3 :=
    hhi.trans ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))
  obtain ⟨C,hC0,hCA,hC3,a,hcofinal,hcap⟩ :=
    StrictCapKnots.exists_knots_of_liminf_gt hf hA hA3 (not_le.mp hnot)
  have hC : C<85459/50000 := hCA.trans (hhi.trans (by norm_num))
  obtain ⟨K,hpeak,hflat,hrise⟩ := hgap f hf a C hC0 hC hC3 hcofinal hcap
  obtain ⟨w,hw,hprofile⟩ := MixedGapReductionVerified.bilateral_of_gap_comparisons harith hf.1 a
    hcofinal K hpeak hflat hrise hC hC3 hcap
  have hR1 : Real.sqrt (C^2-2)<1 := (Real.sqrt_lt' one_pos).mpr (by rw [one_pow]; linarith)
  have hw' : CurvatureProfiles.boundedBy w (max (Real.sqrt (C^2-2)) (1/2)) :=
    fun j => (hw j).trans (le_max_left _ _)
  have hle : Theta.activeNorm q t≤C :=
    ArithmeticLocalizationK.bilateral_cap_ge (R := max (Real.sqrt (C^2-2)) (1/2)) hbox hcritical
      (lt_max_of_lt_right (by norm_num)) (max_lt hR1 (by norm_num)) hw' hprofile
      (hC.le : C≤85459/50000)
  exact not_lt.mpr hle hCA

/-- Steps 2 and 3: `B` is the reciprocal critical norm, and every conjunct of
the exact target is assembled. The limit inferior is the original one. -/
theorem sharp_of_lateGapExclusions_and_arith
    (harith : IncreasingGapReduction.ArithmeticTestComparison) (hgap : LateGapExclusions) :
    Target.SharpMaximumTermTheorem := by
  obtain ⟨q,t,y,hbox,hcritical,hunique,hlo,hhi,htrans,hB,hliminf⟩ :=
    ThetaRoot.exists_critical_triple_with_entire
  have hA : 0<Theta.activeNorm q t := lt_trans (by norm_num) hlo
  have hupper : Mt51a.B≤(Theta.activeNorm q t)⁻¹ :=
    Analytic.B_le_of_lowerRatio_le (inv_nonneg.mpr hA.le)
      (fun f hf => lowerRatio_le_inv_activeNorm harith hgap hbox hcritical hlo hhi hf)
  unfold Target.SharpMaximumTermTheorem
  exact ⟨q,t,y,hbox,hcritical,hunique,hlo,hhi,le_antisymm hupper hB,htrans,hliminf⟩

/-- The sharp theorem from the arithmetic-residue comparison and the three
local exclusions, all four as explicit hypotheses. -/
theorem sharp_of_exclusions_and_arith
    (harith : IncreasingGapReduction.ArithmeticTestComparison)
    (hpeak : PeakExclusion) (hdrop : DropExclusion) (hrise : RiseFlatExclusion) :
    Target.SharpMaximumTermTheorem :=
  sharp_of_lateGapExclusions_and_arith harith (lateGapExclusions_of_exclusions hpeak hdrop hrise)

end
end Erdos513.FinalAssembly
