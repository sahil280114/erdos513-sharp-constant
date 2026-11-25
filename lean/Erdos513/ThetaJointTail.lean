/-
Uniform genuine tails for the six curvature/angular jets in the validated
theta critical-root calculation. This strengthens the loose Section 4
allowance by truncating after n=11 and using radius 281/1000.
Original problem and jet formulas: Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1. AI-assisted formalization, Apache 2.0.
-/
import Erdos513.ThetaJointJets

namespace Erdos513.ThetaJointTail

open Erdos513.ThetaJointJets
open scoped BigOperators

noncomputable section

def radius : ℝ := 281/1000

theorem radius_pos : 0 < radius := by norm_num [radius]
theorem radius_lt_one : radius < 1 := by norm_num [radius]

theorem degreeLoss_le (kind : Kind) : degreeLoss kind ≤ 2 := by
  cases kind <;> decide

theorem curvatureCoeff_le (kind : Kind) (n : ℕ) :
    curvatureCoeff kind n ≤ (n+1)^4 := by
  have hT : Theta.triangular n ≤ (n+1)^2 := by
    exact Nat.choose_le_pow (n+1) 2
  have hpow : (n+1)^2 ≤ (n+1)^4 := by
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hprod : Theta.triangular n*(Theta.triangular n-1) ≤ (n+1)^4 := by
    have h := Nat.mul_le_mul hT ((Nat.sub_le (Theta.triangular n) 1).trans hT)
    nlinarith
  have hone : 1 ≤ (n+1)^4 := Nat.one_le_pow 4 (n+1) (by omega)
  cases kind <;> simp only [curvatureCoeff] <;> omega

def majorant (n : ℕ) : ℝ :=
  2*((n:ℝ)+1)^4*11^n*radius^(Theta.triangular n-2)

theorem majorant_nonneg (n : ℕ) : 0 ≤ majorant n := by
  unfold majorant
  have := radius_pos
  positivity

theorem polynomial_step (n : ℕ) : ((n:ℝ)+2)^4 ≤ 16*((n:ℝ)+1)^4 := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h : (n:ℝ)+2 ≤ 2*((n:ℝ)+1) := by linarith
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+2) h 4
  norm_num [mul_pow] at hp
  exact hp

theorem majorant_step (n : ℕ) (hn : 12 ≤ n) :
    majorant (n+1) ≤ (1/2:ℝ)*majorant n := by
  have ht : 2 ≤ Theta.triangular n := (by omega : 2 ≤ n).trans (Theta.le_triangular n)
  have hexp : Theta.triangular (n+1)-2 = (Theta.triangular n-2)+(n+1) := by
    rw [Theta.triangular_succ]
    omega
  have hp : radius^(n+1) ≤ radius^13 :=
    pow_le_pow_of_le_one radius_pos.le radius_lt_one.le (by omega)
  have hr : 176*radius^13 < (1/2:ℝ) := by norm_num [radius]
  have hratio : 176*radius^(n+1) ≤ (1/2:ℝ) := by linarith
  have hpoly := polynomial_step n
  have hprod := mul_le_mul_of_nonneg_right hpoly
    (show 0 ≤ 2*11^(n+1)*radius^(Theta.triangular n-2)*radius^(n+1) by
      have := radius_pos
      positivity)
  have hlast := mul_le_mul_of_nonneg_right hratio (majorant_nonneg n)
  unfold majorant at ⊢ hlast
  push_cast
  rw [hexp,pow_add radius (Theta.triangular n-2) (n+1),pow_succ (11:ℝ) n]
  rw [pow_succ (11:ℝ) n] at hprod
  nlinarith

theorem majorant_shift_le (n : ℕ) :
    majorant (n+12) ≤ majorant 12*(1/2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hs := majorant_step (n+12) (by omega)
      have hm := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 1/2)
      rw [pow_succ,show n+1+12=n+12+1 by omega]
      linarith

theorem summable_majorant_shift : Summable (fun n : ℕ => majorant (n+12)) := by
  apply Summable.of_nonneg_of_le (fun _ => majorant_nonneg _) majorant_shift_le
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ)<1)).mul_left (majorant 12)

theorem summable_majorant : Summable majorant :=
  (summable_nat_add_iff 12).mp summable_majorant_shift

theorem majorant_tail_lt : (∑' n : ℕ, majorant (n+12)) < (1/10^24:ℝ) := by
  have hgeom : Summable (fun n : ℕ => majorant 12*(1/2:ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ)<1)).mul_left (majorant 12)
  have h := summable_majorant_shift.tsum_le_tsum majorant_shift_le hgeom
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ)<1)] at h
  apply h.trans_lt
  norm_num [majorant,radius,Theta.triangular,Nat.choose]

theorem norm_term_le (kind : Kind) {w : ℂ} {y : ℝ}
    (hw : ‖w‖ ≤ radius) (hy : y ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    ‖term kind w y n‖ ≤ majorant n := by
  have hc : (curvatureCoeff kind n:ℝ) ≤ ((n:ℝ)+1)^4 := by
    exact_mod_cast curvatureCoeff_le kind n
  have hpower : ‖w‖^(Theta.triangular n-degreeLoss kind) ≤ radius^(Theta.triangular n-2) := by
    apply (pow_le_pow_left₀ (norm_nonneg w) hw _).trans
    apply pow_le_pow_of_le_one radius_pos.le radius_lt_one.le
    have h := degreeLoss_le kind
    omega
  have hpoly := ThetaAngularJets.norm_polynomial_le (angularOrder kind) n hy
  rw [term,norm_mul,norm_mul,norm_pow]
  have hcoeff : ‖(curvatureCoeff kind n:ℂ)‖ = (curvatureCoeff kind n:ℝ) := by simp
  rw [hcoeff]
  have hp := mul_le_mul hc hpower (by positivity) (by positivity)
  have h := mul_le_mul hp hpoly (norm_nonneg _)
    (mul_nonneg (by positivity) (pow_nonneg radius_pos.le _))
  simpa [majorant,mul_comm,mul_left_comm,mul_assoc] using h

theorem norm_error_lt (kind : Kind) {w : ℂ} {y : ℝ}
    (hw : ‖w‖ ≤ radius) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ‖error kind w y‖ < (1/10^24:ℝ) := by
  have hs := summable_majorant.of_norm_bounded (norm_term_le kind hw hy)
  have hsum := hs.sum_add_tsum_nat_add 12
  have heq : error kind w y = ∑' n : ℕ, term kind w y (n+12) := by
    unfold error full finitePart
    rw [← hsum]
    ring
  rw [heq]
  exact (tsum_of_norm_bounded summable_majorant_shift.hasSum
    (fun n => norm_term_le kind hw hy (n+12))).trans_lt majorant_tail_lt

theorem error_coordinates (kind : Kind) {w : ℂ} {y : ℝ}
    (hw : ‖w‖ ≤ radius) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |(error kind w y).re| < (1/10^24:ℝ) ∧ |(error kind w y).im| < (1/10^24:ℝ) := by
  have h := norm_error_lt kind hw hy
  exact ⟨(Complex.abs_re_le_norm _).trans_lt h,(Complex.abs_im_le_norm _).trans_lt h⟩

end
end Erdos513.ThetaJointTail
