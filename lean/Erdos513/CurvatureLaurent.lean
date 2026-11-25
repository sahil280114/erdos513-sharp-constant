/-
The actual bilateral curvature profiles as holomorphic Laurent functions,
with exact adjacent-knot scaling. This supplies the radial functions used
in Section11, Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.CurvatureCoefficientProducts
import Erdos513.CurvatureFourierLimit
import Erdos513.ThetaHolomorphic

namespace Erdos513.CurvatureLaurent

open CurvatureProfiles CurvatureCoefficientProducts CurvatureFourierLimit
open Filter
open scoped Topology

noncomputable section

def powerSeries (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n, c n*z^n

theorem summable_powerSeries {c : ℕ → ℂ} {R : ℝ} (hR : 0<R) (hR1 : R<1)
    (hc : ∀ n, ‖c n‖ ≤ R^Theta.triangular n) (z : ℂ) :
    Summable (fun n => c n*z^n) := by
  apply (Theta.summable_gaussian_weight R ‖z‖ hR hR1 (norm_nonneg z)).of_norm_bounded
  intro n
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (norm_nonneg z) n)

theorem differentiable_powerSeries {c : ℕ → ℂ} {R : ℝ} (hR : 0<R) (hR1 : R<1)
    (hc : ∀ n, ‖c n‖ ≤ R^Theta.triangular n) : Differentiable ℂ (powerSeries c) := by
  intro z
  have hD : DifferentiableOn ℂ (powerSeries c) (Metric.ball (0:ℂ) (‖z‖+1)) := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (Theta.summable_gaussian_weight R (‖z‖+1) hR hR1 (by positivity))
    · intro n
      exact ((differentiable_id.pow n).const_mul (c n)).differentiableOn
    · exact Metric.isOpen_ball
    · intro n w hw
      have hn : ‖w‖ ≤ ‖z‖+1 := (by simpa [Metric.mem_ball] using hw : ‖w‖<‖z‖+1).le
      rw [norm_mul,norm_pow]
      exact mul_le_mul (hc n) (pow_le_pow_left₀ (norm_nonneg w) hn n)
        (pow_nonneg (norm_nonneg w) n) (pow_nonneg hR.le _)
  exact hD.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

def positive (w : Curvatures) (k : ℤ) : ℂ → ℂ := powerSeries (positiveProduct w k)
def negative (w : Curvatures) (k : ℤ) : ℂ → ℂ := powerSeries (negativeProduct w k)
def laurent (w : Curvatures) (k : ℤ) (z : ℂ) : ℂ :=
  z*positive w k z+negative w k z⁻¹

theorem summable_positive {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) (z : ℂ) :
    Summable (fun n => positiveProduct w k n*z^n) :=
  summable_powerSeries hR hR1 (norm_positiveProduct_le hR.le hw k) z

theorem summable_negative {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) (z : ℂ) :
    Summable (fun n => negativeProduct w k n*z^n) :=
  summable_powerSeries hR hR1 (norm_negativeProduct_le hR.le hw k) z

theorem differentiable_positive {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) :
    Differentiable ℂ (positive w k) :=
  differentiable_powerSeries hR hR1 (norm_positiveProduct_le hR.le hw k)

theorem differentiable_negative {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) :
    Differentiable ℂ (negative w k) :=
  differentiable_powerSeries hR hR1 (norm_negativeProduct_le hR.le hw k)

/-- Both Laurent tails define a holomorphic function on the punctured plane. -/
theorem differentiableOn_laurent {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) :
    DifferentiableOn ℂ (laurent w k) {z | z≠0} := by
  intro z hz
  exact ((differentiableAt_id.mul (differentiable_positive hR hR1 hw k z)).add
    ((differentiable_negative hR hR1 hw k z⁻¹).comp z
      (differentiableAt_id.inv hz))).differentiableWithinAt

theorem positive_recurrence {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) (z : ℂ) :
    positive w k z=1+w k*z*positive w (k+1) (w k*z) := by
  have hs := (summable_positive hR hR1 hw k z).tsum_eq_zero_add
  simp only [positiveProduct,Finset.range_zero,Finset.prod_empty,pow_zero,mul_one] at hs
  change positive w k z=1+_ at hs
  rw [hs]
  congr 1
  rw [positive,powerSeries,← tsum_mul_left]
  apply tsum_congr
  intro n
  change positiveProduct w k (n+1)*z^(n+1)=
    w k*z*(positiveProduct w (k+1) n*(w k*z)^n)
  rw [positiveProduct_succ,mul_pow,pow_succ,pow_succ]
  ring

theorem negative_recurrence {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) (z : ℂ) :
    negative w (k+1) z=1+w k*z*negative w k (w k*z) := by
  have hs := (summable_negative hR hR1 hw (k+1) z).tsum_eq_zero_add
  simp only [negativeProduct,Finset.range_zero,Finset.prod_empty,pow_zero,mul_one] at hs
  change negative w (k+1) z=1+_ at hs
  rw [hs]
  congr 1
  rw [negative,powerSeries,← tsum_mul_left]
  apply tsum_congr
  intro n
  change negativeProduct w (k+1) (n+1)*z^(n+1)=
    w k*z*(negativeProduct w k n*(w k*z)^n)
  rw [negativeProduct_succ,show k+1-1=k by ring,mul_pow,pow_succ,pow_succ]
  ring

/-- Exact adjacent-knot transport, retaining its complex phase. -/
theorem laurent_recurrence {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ)
    (hk : w k≠0) {z : ℂ} (hz : z≠0) :
    laurent w k z=z*laurent w (k+1) (w k*z) := by
  rw [laurent,laurent,positive_recurrence hR hR1 hw,
    negative_recurrence hR hR1 hw]
  have he : w k*(w k*z)⁻¹=z⁻¹ := by field_simp
  rw [he]
  field_simp
  ring

theorem character_zpow (j : ℤ) (x : ℝ) :
    (Fejer.character 1 x)^j=Fejer.character j x := by
  simp only [Fejer.character,Int.cast_one,one_mul]
  rw [← Complex.exp_int_mul]
  congr 1
  ring

theorem laurent_character {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) (x : ℝ) :
    laurent w k (Fejer.character 1 (2*x))=Fejer.character 1 x*profile w k x := by
  rw [profile_phase_identity hR.le hR1 hw]
  unfold laurent positive negative powerSeries
  rw [← tsum_mul_left]
  congr 1
  · apply tsum_congr
    intro n
    have hp : Fejer.character 1 (2*x)*(Fejer.character 1 (2*x))^n=
        Fejer.character ((n:ℤ)+1) (2*x) := by
      rw [show (n:ℤ)+1=((n+1:ℕ):ℤ) by omega,
        ← character_zpow ((n+1:ℕ):ℤ) (2*x),zpow_natCast,pow_succ]
      ring
    simp only [positiveTerm]
    rw [← hp]
    ring
  · apply tsum_congr
    intro n
    have hp : ((Fejer.character 1 (2*x))⁻¹)^n=Fejer.character (-(n:ℤ)) (2*x) := by
      rw [← character_zpow (-(n:ℤ)) (2*x),zpow_neg,zpow_natCast,inv_pow]
    simp only [negativeTerm,hp]

/-- The Laurent norm on every point of the unit circle is the already
constructed half-angle profile norm. -/
theorem norm_laurent_unit_le {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k x, ‖profile w k x‖ ≤ C) (k : ℤ)
    {z : ℂ} (hz : ‖z‖=1) : ‖laurent w k z‖ ≤ C := by
  obtain ⟨θ,hθ⟩ := (Complex.norm_eq_one_iff z).1 hz
  have he : z=Fejer.character 1 (2*(θ/2)) := by
    simp only [Fejer.character,Int.cast_one,one_mul]
    rw [show 2*(θ/2)=θ by ring,hθ]
  rw [he,laurent_character hR hR1 hw,norm_mul,Fejer.norm_character,one_mul]
  exact hcap k (θ/2)

/-- A zero immediately to the left removes the entire negative Laurent
tail. This exact formula handles the disk endpoint in radial interpolation. -/
theorem laurent_of_left_zero {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ)
    (hk : w (k-1)=0) (z : ℂ) :
    laurent w k z=z*positive w k z+1 := by
  have h := negative_recurrence hR hR1 hw (k-1) z⁻¹
  simp only [sub_add_cancel,hk,zero_mul,add_zero] at h
  rw [laurent,h]

end
end Erdos513.CurvatureLaurent
