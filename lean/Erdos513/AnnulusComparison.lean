/-
Interpolation between maximum-term knots by the maximum modulus principle.
This proves the Section2 interpolation without a logarithmic reformulation.
-/
import Erdos513.AnalyticBasic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

namespace Erdos513.Analytic

open Set Metric

/-- A monomial circle bound on both boundaries of an annulus holds throughout it. -/
theorem norm_le_monomial_on_annulus {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ)
    (hinner : ∀ z : ℂ, ‖z‖ = a → ‖f z‖ ≤ C * a ^ n)
    (houter : ∀ z : ℂ, ‖z‖ = b → ‖f z‖ ≤ C * b ^ n)
    {z : ℂ} (hz : a ≤ ‖z‖ ∧ ‖z‖ ≤ b) : ‖f z‖ ≤ C * ‖z‖ ^ n := by
  let U : Set ℂ := (fun w => ‖w‖) ⁻¹' Icc a b
  have hclosed : IsClosed U := isClosed_Icc.preimage continuous_norm
  have hbounded : Bornology.IsBounded U := by
    apply (show Bornology.IsBounded (closedBall (0 : ℂ) b) from isBounded_closedBall).subset
    intro w hw
    simpa [mem_closedBall, dist_zero_right] using hw.2
  have hne : ∀ w ∈ U, w ≠ 0 := by
    intro w hw heq
    have hwa : a ≤ ‖w‖ := hw.1
    rw [heq, norm_zero] at hwa
    exact (not_le_of_gt ha) hwa
  have hd : DifferentiableOn ℂ (fun w : ℂ => f w / w ^ n) U := by
    exact hf.differentiableOn.div (differentiable_id.pow n).differentiableOn
      (fun w hw => pow_ne_zero _ (hne w hw))
  have hboundary : ∀ w ∈ frontier U, ‖f w / w ^ n‖ ≤ C := by
    intro w hw
    have hfront := continuous_norm.frontier_preimage_subset (Icc a b) hw
    rw [frontier_Icc hab] at hfront
    rcases hfront with heq | heq
    · change ‖w‖ = a at heq
      rw [norm_div, norm_pow, heq]
      exact (div_le_iff₀ (pow_pos ha n)).mpr (hinner w heq)
    · have heq' : ‖w‖ = b := heq
      rw [norm_div, norm_pow, heq']
      exact (div_le_iff₀ (pow_pos (ha.trans_le hab) n)).mpr (houter w heq')
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hbounded
    (hclosed.diffContOnCl_iff.mpr hd) hboundary (subset_closure hz)
  rw [norm_div, norm_pow] at hmax
  exact (div_le_iff₀ (pow_pos (ha.trans_le hz.1) n)).mp hmax

theorem norm_le_circle_max {f : ℂ → ℂ} (hf : Continuous f) {r : ℝ}
    {z : ℂ} (hz : ‖z‖ = r) : ‖f z‖ ≤ Mt51a.maxModulus f r := by
  apply le_csSup
  · exact ((isCompact_sphere (0 : ℂ) r).image (hf.norm)).bddAbove
  · exact ⟨z, by simpa [Metric.mem_sphere] using hz, rfl⟩

theorem circle_max_le {f : ℂ → ℂ} {r C : ℝ} (hr : 0 ≤ r)
    (h : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ C) : Mt51a.maxModulus f r ≤ C := by
  apply csSup_le
  · refine ⟨‖f (r : ℂ)‖, (r : ℂ), ?_, rfl⟩
    simp [Metric.mem_sphere, Complex.norm_real, abs_of_nonneg hr]
  · rintro _ ⟨z, hz, rfl⟩
    exact h z (by simpa [Metric.mem_sphere] using hz)

/-- If one Taylor index is maximal at both endpoint circles, a common bound for
`M/μ` at those circles remains valid at every intermediate radius. -/
theorem maxModulus_le_between_active {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hC : 0 ≤ C) (n : ℕ) (hna : Mt51a.IsMax f a n) (hnb : Mt51a.IsMax f b n)
    (hMa : Mt51a.maxModulus f a ≤ C * Mt51a.maxTerm f a)
    (hMb : Mt51a.maxModulus f b ≤ C * Mt51a.maxTerm f b)
    {r : ℝ} (hr : a ≤ r ∧ r ≤ b) :
    Mt51a.maxModulus f r ≤ C * Mt51a.maxTerm f r := by
  have hb : 0 < b := ha.trans_le hab
  have hr0 : 0 < r := ha.trans_le hr.1
  rw [Mt51a.maxTerm_eq_of_isMax hna] at hMa
  rw [Mt51a.maxTerm_eq_of_isMax hnb] at hMb
  have hbound : Mt51a.maxModulus f r ≤ C * Mt51a.term f r n := by
    apply circle_max_le hr0.le
    intro z hz
    have hinner : ∀ w : ℂ, ‖w‖ = a →
        ‖f w‖ ≤ (C * ‖Mt51a.coeff f n‖) * a ^ n := by
      intro w hw
      simpa [Mt51a.term, mul_assoc] using (norm_le_circle_max hf.continuous hw).trans hMa
    have houter : ∀ w : ℂ, ‖w‖ = b →
        ‖f w‖ ≤ (C * ‖Mt51a.coeff f n‖) * b ^ n := by
      intro w hw
      simpa [Mt51a.term, mul_assoc] using (norm_le_circle_max hf.continuous hw).trans hMb
    have h := norm_le_monomial_on_annulus hf ha hab n hinner houter
      (z := z) (by simpa [hz] using hr)
    simpa [Mt51a.term, hz, mul_assoc] using h
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact le_ciSup (Mt51a.bddAbove_term hf hr0) n

end Erdos513.Analytic
