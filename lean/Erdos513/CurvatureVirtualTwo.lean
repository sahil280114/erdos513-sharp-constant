/-
The depth-two virtual-radius estimate before the stronger lower-curvature
condition is available. This proves the actual 0.0075 slack used in A5 of
Section11, Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.CurvatureKnotTransport

namespace Erdos513.CurvatureVirtualTwo

open CurvatureProfiles CurvatureLaurent CurvatureRadial CurvatureKnotTransport

noncomputable section

theorem norm_virtual_two {w : Curvatures} {R : ℝ} (hR : 0<R) (k : ℤ)
    {z : ℂ} (hz : ‖z‖=1) :
    ‖virtualLeft w k R 2 z‖=R*‖laurent w k ((R:ℂ)^2*z)‖ := by
  have he : ‖(R:ℂ)^2*z‖=R^2 := by
    simp [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,hz]
  rw [virtualLeft,leftOriented,norm_mul,norm_pow,norm_div,he,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  norm_num [Theta.triangular]
  field_simp

/-- At depth two the only possible maximizing displacements are one and
two, giving the exact maximum appearing in the source's weakened correction. -/
theorem norm_virtual_two_le_max {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k x, ‖profile w k x‖ ≤ C) (k : ℤ)
    {z : ℂ} (hz : ‖z‖=1) :
    ‖virtualLeft w k R 2 z‖ ≤ C*max R (‖w (k-1)‖/R) := by
  have hC : 0 ≤ C := (norm_nonneg (profile w 0 0)).trans (hcap 0 0)
  let y := (R:ℂ)^2*z
  have he : ‖y‖=R^2 := by
    simp [y,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,hz]
  have hy : y≠0 := norm_pos_iff.mp (he ▸ sq_pos_of_pos hR)
  rw [norm_virtual_two hR k hz]
  change R*‖laurent w k y‖ ≤ _
  by_cases hb : ‖w (k-1)‖ ≤ R^2
  · have hh := norm_between_left_knots hR hR1 hw hcap k
      (z := y) (by rw [he]; exact ⟨hb,pow_le_one₀ hR.le hR1.le⟩)
    calc
      _ ≤ R*C := mul_le_mul_of_nonneg_left hh hR.le
      _ = C*R := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hC
  · have hv0 : 0<‖w (k-1)‖ := (sq_pos_of_pos hR).trans (lt_of_not_ge hb)
    have hv : w (k-1)≠0 := norm_pos_iff.mp hv0
    have ha : ‖w ((k-1)-1)‖ ≤ ‖y/w (k-1)‖ ∧ ‖y/w (k-1)‖ ≤ 1 := by
      rw [norm_div,he]
      refine ⟨(le_div_iff₀ hv0).mpr ?_,(div_le_one hv0).mpr (lt_of_not_ge hb).le⟩
      calc
        _ ≤ R*R := mul_le_mul (hw _) (hw _) (norm_nonneg _) hR.le
        _ = R^2 := by ring
    have hh := norm_between_left_knots hR hR1 hw hcap (k-1) ha
    rw [norm_backward hR hR1 hw k hv hy,he]
    calc
      _ ≤ R*(‖w (k-1)‖/R^2*C) := by gcongr
      _ = C*(‖w (k-1)‖/R) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hC

theorem norm_virtual_two_le_slack {w : Curvatures} {R m C ε : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k x, ‖profile w k x‖ ≤ C) (k : ℤ)
    (hm : m ≤ ‖w (k-1)‖) (hε : 0 ≤ ε) (hslack : R ≤ m/R+ε)
    {z : ℂ} (hz : ‖z‖=1) :
    ‖virtualLeft w k R 2 z‖ ≤ C*(‖w (k-1)‖/R+ε) := by
  have hC : 0 ≤ C := (norm_nonneg (profile w 0 0)).trans (hcap 0 0)
  apply (norm_virtual_two_le_max hR hR1 hw hcap k hz).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply max_le
  · have h := div_le_div_of_nonneg_right hm hR.le
    linarith
  · linarith

/-- Exact source constants R=0.32, m=0.10, epsilon=0.0075. -/
theorem norm_virtual_two_source_slack {w : Curvatures} {C : ℝ}
    (hw : boundedBy w (8/25)) (hcap : ∀ k x, ‖profile w k x‖ ≤ C)
    (k : ℤ) (hm : 1/10 ≤ ‖w (k-1)‖) {z : ℂ} (hz : ‖z‖=1) :
    ‖virtualLeft w k (8/25) 2 z‖ ≤ C*(‖w (k-1)‖/(8/25)+3/400) :=
  norm_virtual_two_le_slack (by norm_num) (by norm_num) hw hcap k hm
    (by norm_num) (by norm_num) hz

end
end Erdos513.CurvatureVirtualTwo
