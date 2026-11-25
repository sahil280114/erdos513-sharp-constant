/-
Finite iterated transport and sharp radial coefficient normalization for
bilateral curvature models. These prove the stronger virtual-circle bounds
used in the corrected angular rows of Section11, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.CurvatureRadial

namespace Erdos513.CurvatureKnotTransport

open CurvatureProfiles CurvatureCoefficientProducts CurvatureLaurent CurvatureRadial

noncomputable section

def leftScale (w : Curvatures) (k : ℤ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, w (k-1-(j:ℤ))

theorem leftScale_zero (w : Curvatures) (k : ℤ) : leftScale w k 0=1 := by
  simp [leftScale]

theorem leftScale_succ (w : Curvatures) (k : ℤ) (n : ℕ) :
    leftScale w k (n+1)=leftScale w k n*w (k-1-(n:ℤ)) := by
  simp only [leftScale,Finset.prod_range_succ]

theorem leftScale_first (w : Curvatures) (k : ℤ) (n : ℕ) :
    leftScale w k (n+1)=w (k-1)*leftScale w (k-1) n := by
  unfold leftScale
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero,sub_zero]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  congr 1
  push_cast
  ring

theorem leftScale_ne_zero {w : Curvatures} (hw : ∀ k, w k≠0) (k : ℤ) (n : ℕ) :
    leftScale w k n≠0 := by
  unfold leftScale
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => hw _)

theorem norm_leftScale_le {w : Curvatures} {R : ℝ} (hR : 0 ≤ R)
    (hw : boundedBy w R) (k : ℤ) (n : ℕ) : ‖leftScale w k n‖ ≤ R^n := by
  simp only [leftScale,norm_prod]
  calc
    _ ≤ ∏ _j ∈ Finset.range n, R :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hw _)
    _ = R^n := by simp

theorem le_norm_leftScale {w : Curvatures} {m : ℝ} (hm : 0 ≤ m)
    (hw : ∀ k, m ≤ ‖w k‖) (k : ℤ) (n : ℕ) : m^n ≤ ‖leftScale w k n‖ := by
  simp only [leftScale,norm_prod]
  calc
    _ = ∏ _j ∈ Finset.range n, m := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hm) (fun j _ => hw _)

theorem laurent_backward {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ)
    (hv : w (k-1)≠0) {z : ℂ} (hz : z≠0) :
    laurent w k z=(w (k-1)/z)*laurent w (k-1) (z/w (k-1)) := by
  have h := laurent_recurrence hR hR1 hw (k-1) hv (div_ne_zero hz hv)
  rw [sub_add_cancel,show w (k-1)*(z/w (k-1))=z by field_simp] at h
  rw [h]
  field_simp

/-- Exact finite transport across any number of nonzero knot spacings. -/
theorem laurent_transport {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (hne : ∀ k, w k≠0)
    (n : ℕ) (k : ℤ) {z : ℂ} (hz : z≠0) :
    laurent w k z=negativeProduct w k n/z^n*
      laurent w (k-(n:ℤ)) (z/leftScale w k n) := by
  induction n generalizing k z with
  | zero => simp [negativeProduct,leftScale]
  | succ n ih =>
    rw [laurent_backward hR hR1 hw k (hne _) hz,
      ih (k-1) (div_ne_zero hz (hne _)),negativeProduct_succ,leftScale_first]
    have hi : k-1-(n:ℤ)=k-((n+1:ℕ):ℤ) := by push_cast; ring
    have hz' : (z/w (k-1))/leftScale w (k-1) n=
        z/(w (k-1)*leftScale w (k-1) n) := by ring
    rw [hi,hz',div_pow,pow_succ,pow_succ]
    field_simp

/-- Between the two specified left knot radii, the exact normalizing
coefficient controls the full Laurent norm. -/
theorem norm_laurent_le_at_left_interval {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (hne : ∀ k, w k≠0)
    (hcap : ∀ k x, ‖profile w k x‖ ≤ C) (n : ℕ) (k : ℤ)
    {z : ℂ} (hz : z≠0)
    (hi : ‖leftScale w k (n+1)‖ ≤ ‖z‖ ∧ ‖z‖ ≤ ‖leftScale w k n‖) :
    ‖laurent w k z‖ ≤ C*(‖negativeProduct w k n‖/‖z‖^n) := by
  have hp : 0<‖leftScale w k n‖ := norm_pos_iff.mpr (leftScale_ne_zero hne k n)
  have ha : ‖w ((k-(n:ℤ))-1)‖ ≤ ‖z/leftScale w k n‖ ∧
      ‖z/leftScale w k n‖ ≤ 1 := by
    rw [norm_div]
    refine ⟨(le_div_iff₀ hp).mpr ?_,(div_le_one hp).mpr hi.2⟩
    have h := hi.1
    rw [leftScale_succ,norm_mul] at h
    rw [show k-(n:ℤ)-1=k-1-(n:ℤ) by ring,mul_comm]
    exact h
  have h := norm_between_left_knots hR hR1 hw hcap (k-(n:ℤ)) ha
  rw [laurent_transport hR hR1 hw hne n k hz,norm_mul,norm_div,norm_pow]
  exact (mul_le_mul_of_nonneg_left h
    (div_nonneg (norm_nonneg (negativeProduct w k n))
      (pow_nonneg (norm_nonneg z) n))).trans_eq (mul_comm _ _)

theorem virtual_factor_identity {R : ℝ} (hR : 0<R) (n : ℕ) (C a : ℝ) :
    R^Theta.triangular (n+1)*(C*(a/(R^(n+1))^n)/R^(n+1))=
      C*(a/R^Theta.triangular n) := by
  have he : Theta.triangular (n+1)+Theta.triangular n=(n+1)*(n+1) := by
    rw [Theta.triangular_succ]
    nlinarith [Theta.two_mul_triangular n]
  have hp : R^Theta.triangular (n+1)*R^Theta.triangular n=
      (R^(n+1))^n*R^(n+1) := by
    rw [← pow_add,he,← pow_succ,pow_mul]
  field_simp
  linear_combination C*a*hp

/-- The corrected virtual-circle cap is the modulus of the individual
normalized outward product whenever the lower-radius condition holds. -/
theorem norm_virtualLeft_le_product {w : Curvatures} {R m C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hm : 0<m) (hwm : ∀ k, m ≤ ‖w k‖)
    (hcap : ∀ k x, ‖profile w k x‖ ≤ C) (n : ℕ) (k : ℤ)
    (hdepth : R^(n+1) ≤ m^n) {z : ℂ} (hz : ‖z‖=1) :
    ‖virtualLeft w k R (n+1) z‖ ≤ C*(‖negativeProduct w k n‖/R^Theta.triangular n) := by
  have hne : ∀ k, w k≠0 := fun k => norm_pos_iff.mp (hm.trans_le (hwm k))
  have he : ‖(R:ℂ)^(n+1)*z‖=R^(n+1) := by
    simp [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,hz]
  have hzn : (R:ℂ)^(n+1)*z≠0 := norm_pos_iff.mp (he ▸ pow_pos hR (n+1))
  have hi : ‖leftScale w k (n+1)‖ ≤ ‖(R:ℂ)^(n+1)*z‖ ∧
      ‖(R:ℂ)^(n+1)*z‖ ≤ ‖leftScale w k n‖ := by
    rw [he]
    exact ⟨norm_leftScale_le hR.le hw k (n+1),
      hdepth.trans (le_norm_leftScale hm.le hwm k n)⟩
  have hb := norm_laurent_le_at_left_interval hR hR1 hw hne hcap n k hzn hi
  rw [he] at hb
  rw [virtualLeft,leftOriented,norm_mul,norm_pow,norm_div,he,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  calc
    _ ≤ R^Theta.triangular (n+1)*
        (C*(‖negativeProduct w k n‖/(R^(n+1))^n)/R^(n+1)) := by gcongr
    _ = _ := virtual_factor_identity hR n C ‖negativeProduct w k n‖

end
end Erdos513.CurvatureKnotTransport
