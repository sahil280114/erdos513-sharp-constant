/-
Radial maximum-modulus interpolation for the actual bilateral curvature
functions, including zero-curvature disk endpoints. Section11 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.CurvatureLaurent
import Mathlib.Analysis.Complex.AbsMax

namespace Erdos513.CurvatureRadial

open CurvatureProfiles CurvatureLaurent Set Metric

noncomputable section

theorem norm_le_annulus {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | z≠0}) {a b C : ℝ}
    (ha : 0<a) (hab : a ≤ b)
    (hi : ∀ z : ℂ, ‖z‖=a → ‖f z‖ ≤ C)
    (ho : ∀ z : ℂ, ‖z‖=b → ‖f z‖ ≤ C)
    {z : ℂ} (hz : a ≤ ‖z‖ ∧ ‖z‖ ≤ b) : ‖f z‖ ≤ C := by
  let U : Set ℂ := (fun w => ‖w‖) ⁻¹' Icc a b
  have hc : IsClosed U := isClosed_Icc.preimage continuous_norm
  have hb : Bornology.IsBounded U := by
    apply (isBounded_closedBall (x := (0:ℂ)) (r := b)).subset
    intro w hw
    simpa [mem_closedBall,dist_zero_right] using hw.2
  have hd : DifferentiableOn ℂ f U := hf.mono (by
    intro w hw he
    have h : a ≤ ‖w‖ := hw.1
    rw [he,norm_zero] at h
    exact (not_le_of_gt ha) h)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le hb
    (hc.diffContOnCl_iff.mpr hd) _ (subset_closure hz)
  intro w hw
  have hh := continuous_norm.frontier_preimage_subset (Icc a b) hw
  rw [frontier_Icc hab] at hh
  rcases hh with hh | hh
  · exact hi w hh
  · exact ho w hh

theorem norm_le_unit_disk {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C : ℝ}
    (hc : ∀ z : ℂ, ‖z‖=1 → ‖f z‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ C := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall (x := (0:ℂ)) (r := (1:ℝ)))
    (isClosed_closedBall.diffContOnCl_iff.mpr hf.differentiableOn) _
    (subset_closure (by simpa [mem_closedBall,dist_zero_right] using hz))
  intro w hw
  exact hc w (by simpa [mem_sphere,dist_zero_right] using frontier_closedBall_subset_sphere hw)

/-- Exact backward radial normalization at an arbitrary nonzero point. -/
theorem norm_backward {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ)
    (hv : w (k-1)≠0) {z : ℂ} (hz : z≠0) :
    ‖laurent w k z‖=‖w (k-1)‖/‖z‖*‖laurent w (k-1) (z/w (k-1))‖ := by
  have h := laurent_recurrence hR hR1 hw (k-1) hv (div_ne_zero hz hv)
  rw [sub_add_cancel,show w (k-1)*(z/w (k-1))=z by field_simp] at h
  have hh := congrArg norm h
  rw [norm_mul,norm_div] at hh
  rw [hh]
  field_simp

/-- The region between a knot and its preceding knot has the same cap
relative to their common constant term. A zero spacing parameter is handled
on the whole disk, without an inverse or a missing limiting argument. -/
theorem norm_between_left_knots {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k x, ‖profile w k x‖ ≤ C) (k : ℤ)
    {z : ℂ} (hz : ‖w (k-1)‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1) : ‖laurent w k z‖ ≤ C := by
  by_cases hv : w (k-1)=0
  · let g (z : ℂ) := z*positive w k z+1
    have hd : Differentiable ℂ g :=
      (differentiable_id.mul (differentiable_positive hR hR1 hw k)).add_const 1
    have he (z : ℂ) : laurent w k z=g z := laurent_of_left_zero hR hR1 hw k hv z
    rw [he]
    apply norm_le_unit_disk hd _ hz.2
    intro y hy
    rw [← he]
    exact norm_laurent_unit_le hR hR1 hw hcap k hy
  · have hv0 : 0<‖w (k-1)‖ := norm_pos_iff.mpr hv
    apply norm_le_annulus (differentiableOn_laurent hR hR1 hw k) hv0
      ((hw (k-1)).trans hR1.le) _ (fun y hy => norm_laurent_unit_le hR hR1 hw hcap k hy) hz
    intro y hy
    have hy0 : y≠0 := norm_pos_iff.mp (hy ▸ hv0)
    have harg : ‖y/w (k-1)‖=1 := by rw [norm_div,hy,div_self hv0.ne']
    rw [norm_backward hR hR1 hw k hv hy0,hy,div_self hv0.ne',one_mul]
    exact norm_laurent_unit_le hR hR1 hw hcap (k-1) harg

/-- Uniform radial Gaussian bound, proved by actual knot interpolation and
finite backward transport. It includes arbitrary vanishing curvatures. -/
theorem scaled_norm_le_of_radius {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k x, ‖profile w k x‖ ≤ C) (n : ℕ) (k : ℤ)
    {z : ℂ} (hz : R^(n+1) ≤ ‖z‖ ∧ ‖z‖ ≤ 1) :
    R^Theta.triangular n*‖laurent w k z‖ ≤ C := by
  induction n generalizing k z with
  | zero =>
    simp only [Theta.triangular_zero,pow_zero,one_mul]
    apply norm_between_left_knots hR hR1 hw hcap k
    exact ⟨(hw (k-1)).trans (by simpa using hz.1),hz.2⟩
  | succ n ih =>
    by_cases hb : ‖w (k-1)‖ ≤ ‖z‖
    · calc
        _ ≤ ‖laurent w k z‖ := mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ hR.le hR1.le)
        _ ≤ C := norm_between_left_knots hR hR1 hw hcap k ⟨hb,hz.2⟩
    · have hz0 : 0<‖z‖ := (pow_pos hR _).trans_le hz.1
      have hv0 : 0<‖w (k-1)‖ := hz0.trans (lt_of_not_ge hb)
      have hs : R^(n+1)*‖w (k-1)‖ ≤ ‖z‖ := by
        calc
          _ ≤ R^(n+1)*R := mul_le_mul_of_nonneg_left (hw _) (pow_nonneg hR.le _)
          _ = R^(n+1+1) := (pow_succ _ _).symm
          _ ≤ ‖z‖ := hz.1
      have harg : R^(n+1) ≤ ‖z/w (k-1)‖ ∧ ‖z/w (k-1)‖ ≤ 1 := by
        rw [norm_div]
        exact ⟨(le_div_iff₀ hv0).mpr hs,(div_le_one hv0).mpr (lt_of_not_ge hb).le⟩
      have hi := ih (k-1) harg
      have ht : R^(n+1)*(‖w (k-1)‖/‖z‖) ≤ 1 := by
        rw [← mul_div_assoc]
        exact (div_le_one hz0).mpr hs
      rw [norm_backward hR hR1 hw k (norm_pos_iff.mp hv0) (norm_pos_iff.mp hz0),
        Theta.triangular_succ,pow_add]
      calc
        _ = (R^(n+1)*(‖w (k-1)‖/‖z‖))*
            (R^Theta.triangular n*‖laurent w (k-1) (z/w (k-1))‖) := by ring
        _ ≤ 1*(R^Theta.triangular n*‖laurent w (k-1) (z/w (k-1))‖) :=
          mul_le_mul_of_nonneg_right ht (mul_nonneg (pow_nonneg hR.le _) (norm_nonneg _))
        _ ≤ C := by simpa using hi

def leftOriented (w : Curvatures) (k : ℤ) (z : ℂ) : ℂ := laurent w k z/z

def virtualLeft (w : Curvatures) (k : ℤ) (R : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (R:ℂ)^Theta.triangular n*leftOriented w k ((R:ℂ)^n*z)

/-- Every ordinary virtual circle used in the localization tables has
the original cap. This is a theorem about the full infinite Laurent series. -/
theorem norm_virtualLeft_le {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k x, ‖profile w k x‖ ≤ C) (k : ℤ) (n : ℕ)
    {z : ℂ} (hz : ‖z‖=1) : ‖virtualLeft w k R n z‖ ≤ C := by
  cases n with
  | zero =>
    simp only [virtualLeft,Theta.triangular_zero,pow_zero,one_mul,leftOriented,
      norm_div,hz,div_one]
    exact norm_laurent_unit_le hR hR1 hw hcap k hz
  | succ n =>
    have he : ‖(R:ℂ)^(n+1)*z‖=R^(n+1) := by
      simp [norm_mul,norm_pow,Complex.norm_real,abs_of_pos hR,hz]
    have h := scaled_norm_le_of_radius hR hR1 hw hcap n k
      (z := (R:ℂ)^(n+1)*z) (by rw [he]; exact ⟨le_rfl,pow_le_one₀ hR.le hR1.le⟩)
    rw [virtualLeft,leftOriented,norm_mul,norm_pow,norm_div,he,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,Theta.triangular_succ,pow_add]
    convert h using 1
    field_simp

end
end Erdos513.CurvatureRadial
