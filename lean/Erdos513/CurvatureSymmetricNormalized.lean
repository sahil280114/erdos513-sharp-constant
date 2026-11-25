/-
Exact two-circle series at an attained curvature maximum, including its
uniform infinite tail. Section 11/Table A2, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.CurvatureSymmetricSeries
import Erdos513.ArithmeticGroupedRows

namespace Erdos513.CurvatureSymmetricNormalized

open CurvatureProfiles CurvatureSymmetric CurvatureSymmetricSeries
open ArithmeticGroupedRows
open scoped BigOperators
noncomputable section

def coefficient (w : Curvatures) (k : ℤ) (x : ℝ) (ξ : ℂ) (n : ℕ) : ℂ :=
  outwardMean w k n*ξ^(n+1)/(x:ℂ)^n

@[simp] theorem coefficient_zero (w : Curvatures) (k : ℤ) (x : ℝ) (ξ : ℂ) :
    coefficient w k x ξ 0=ξ := by simp [coefficient,outwardMean_zero]

theorem triangular_pred_add (n : ℕ) : Theta.triangular n=Theta.triangular (n-1)+n := by
  cases n with
  | zero => simp
  | succ n => simpa using Theta.triangular_succ n

theorem norm_coefficient_le {w : Curvatures} {x : ℝ} (hx : 0<x)
    (hw : boundedBy w x) (k : ℤ) {ξ : ℂ} (hξ : ‖ξ‖=1) (n : ℕ) :
    ‖coefficient w k x ξ n‖ ≤ x^Theta.triangular (n-1) := by
  rw [coefficient,norm_div,norm_mul,norm_pow,hξ,one_pow,mul_one,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  apply (div_le_iff₀ (pow_pos hx n)).mpr
  have h := norm_outwardMean_le hx.le hw k n
  simpa only [triangular_pred_add n,pow_add] using h

theorem basis_zero (x : ℝ) (n : ℕ) (z : ℂ) :
    basis x (n+1) 0 z=(x:ℂ)^n*(z⁻¹)^(n+1)+(x:ℂ)^(2*n+1)*z^(n+1) := by
  simp only [basis,Nat.add_sub_cancel,show 2*(n+1)-1=2*n+1 by omega,
    zpow_neg,zpow_natCast,inv_pow,ite_true,Nat.zero_ne_one,ite_false,mul_zero,add_zero]

theorem basis_one (x : ℝ) (n : ℕ) (z : ℂ) :
    basis x (n+1) 1 z=(z⁻¹)^(n+1)+(x:ℂ)^(3*(n+1))*z^(n+1) := by
  simp only [basis,zpow_neg,zpow_natCast,inv_pow,ite_true,Nat.one_ne_zero,
    ite_false,mul_zero,zero_add]

theorem term_zero {w : Curvatures} (k : ℤ) {x : ℝ} (hx : x≠0)
    (ξ z : ℂ) (n : ℕ) :
    coefficient w k x ξ n*basis x (n+1) 0 z=term w k x ξ z n := by
  have hx' : (x:ℂ)≠0 := by exact_mod_cast hx
  rw [basis_zero]
  simp only [coefficient,term,pow_add,pow_mul,pow_one]
  field_simp
  ring

theorem term_one {w : Curvatures} (k : ℤ) {x : ℝ} (hx : x≠0)
    (ξ z : ℂ) (n : ℕ) :
    coefficient w k x ξ n*basis x (n+1) 1 z=
      (x:ℂ)*term w k x ξ ((x:ℂ)*z) n := by
  have hx' : (x:ℂ)≠0 := by exact_mod_cast hx
  rw [basis_one]
  simp only [coefficient,term,mul_inv_rev,mul_pow,pow_add,pow_mul,pow_one,inv_pow]
  field_simp
  ring

theorem hasSum_normalized {w : Curvatures} {x : ℝ}
    (hx : 0<x) (hx1 : x<1) (hw : boundedBy w x) (k : ℤ)
    {ξ z : ℂ} (hξ : ξ≠0) (hz : z≠0) (hu : w (k-1)=(x:ℂ)*ξ^2)
    (g : ℕ) (hg : g≤1) :
    HasSum (fun n => coefficient w k x ξ n*basis x (n+1) g z)
      (virtualSymmetric w k ξ x g z-constant x g) := by
  have hx' : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  interval_cases g
  · have h := hasSum_terms hx hx1 hw k x ξ z
    convert h using 1
    · funext n
      exact term_zero k hx.ne' ξ z n
    · simp only [virtualSymmetric,Theta.triangular_zero,pow_zero,one_mul]
      norm_num [constant]
      rw [symmetric_formula hx hx1 hw k hξ hz hu]
      ring
  · have h := (hasSum_terms hx hx1 hw k x ξ ((x:ℂ)*z)).mul_left (x:ℂ)
    have hs := symmetric_formula hx hx1 hw k hξ (mul_ne_zero hx' hz) hu
    convert h using 1
    · funext n
      exact term_one k hx.ne' ξ z n
    · simp only [virtualSymmetric,Theta.triangular_succ,Theta.triangular_zero,
        zero_add,pow_one]
      norm_num [constant]
      rw [hs]
      ring

theorem norm_basis_zero_le_one {x : ℝ} (hx : x∈Set.Icc 0 (17/25))
    {z : ℂ} (hz : ‖z‖=1) (n : ℕ) (hn : 1≤n) :
    ‖basis x (n+1) 0 z‖ ≤ 1 := by
  rw [basis_zero]
  have h := norm_add_le ((x:ℂ)^n*(z⁻¹)^(n+1)) ((x:ℂ)^(2*n+1)*z^(n+1))
  simp only [norm_mul,norm_pow,norm_inv,hz,inv_one,one_pow,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1] at h
  have hx1 : x≤1 := by linarith [hx.2]
  have h0 : x^n≤x := by simpa using pow_le_pow_of_le_one hx.1 hx1 hn
  have h1 : x^(2*n+1)≤x^3 := pow_le_pow_of_le_one hx.1 hx1 (by omega)
  have h3 : x^3≤(17/25:ℝ)^3 := pow_le_pow_left₀ hx.1 hx.2 3
  nlinarith [hx.2]

theorem norm_basis_one_tail_le {x : ℝ} (hx : x∈Set.Icc 0 1)
    {z : ℂ} (hz : ‖z‖=1) (n : ℕ) (hn : 6≤n) :
    ‖basis x (n+1) 1 z‖ ≤ 1+x^21 := by
  rw [basis_one]
  have h := norm_add_le ((z⁻¹)^(n+1)) ((x:ℂ)^(3*(n+1))*z^(n+1))
  simp only [norm_mul,norm_pow,norm_inv,hz,inv_one,one_pow,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1] at h
  have hp : x^(3*(n+1))≤x^21 := pow_le_pow_of_le_one hx.1 hx.2 (by omega)
  linarith

theorem norm_basis_tail_le {x : ℝ} (hx : x∈Set.Icc 0 (17/25))
    {z : ℂ} (hz : ‖z‖=1) (n : ℕ) (hn : 6≤n) (g : ℕ) (hg : g≤1) :
    ‖basis x (n+1) g z‖ ≤ 1+x^21 := by
  interval_cases g
  · exact (norm_basis_zero_le_one hx hz n (by omega)).trans
      (by linarith [pow_nonneg hx.1 21])
  · exact norm_basis_one_tail_le ⟨hx.1,by linarith [hx.2]⟩ hz n hn

theorem normalized_tail_bound {w : Curvatures} {x : ℝ}
    (hx : 0<x) (hxhi : x≤17/25) (hw : boundedBy w x) (k : ℤ)
    {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1)
    (g : ℕ) (hg : g≤1) (j : ℕ) :
    ‖coefficient w k x ξ (j+6)*basis x (j+6+1) g z‖ ≤
      ((1+x^21)*x^15)*(x^6)^j := by
  have hx1 : x≤1 := by linarith
  have ha := norm_coefficient_le hx hw k hξ (j+6)
  have hb := norm_basis_tail_le ⟨hx.le,hxhi⟩ hz (j+6) (by omega) g hg
  have ht : 15+6*j≤Theta.triangular (j+6-1) := by
    have h := triangular_add_lower 5 j
    norm_num [Theta.triangular_eq] at h
    simpa only [show j+6-1=5+j by omega,Theta.triangular_eq] using h
  have hp : x^Theta.triangular (j+6-1)≤x^(15+6*j) := pow_le_pow_of_le_one hx.le hx1 ht
  rw [norm_mul]
  calc
    _ ≤ x^Theta.triangular (j+6-1)*(1+x^21) :=
      mul_le_mul ha hb (norm_nonneg _) (pow_nonneg hx.le _)
    _ ≤ x^(15+6*j)*(1+x^21) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by rw [pow_add,pow_mul]; ring

theorem norm_virtual_sub_polynomial_le {w : Curvatures} {x : ℝ}
    (hx : 0<x) (hxhi : x≤17/25) (hw : boundedBy w x) (k : ℤ)
    {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1)
    (hu : w (k-1)=(x:ℂ)*ξ^2) (g : ℕ) (hg : g≤1) :
    ‖virtualSymmetric w k ξ x g z-polynomial (coefficient w k x ξ) x 6 g z‖ ≤
      ArithmeticA2.tail x := by
  have hx1 : x<1 := by linarith
  have hξ0 : ξ≠0 := norm_ne_zero_iff.mp (by rw [hξ]; norm_num)
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hs := hasSum_normalized hx hx1 hw k hξ0 hz0 hu g hg
  have he := hs.summable.sum_add_tsum_nat_add 6
  rw [hs.tsum_eq] at he
  have hh : virtualSymmetric w k ξ x g z-polynomial (coefficient w k x ξ) x 6 g z=
      ∑' j,coefficient w k x ξ (j+6)*basis x (j+6+1) g z := by
    unfold polynomial
    linear_combination -he
  rw [hh]
  have hgseries := (hasSum_geometric_of_lt_one (pow_nonneg hx.le 6)
    (pow_lt_one₀ hx.le hx1 (by omega : (6:ℕ)≠0))).mul_left ((1+x^21)*x^15)
  have hb := tsum_of_norm_bounded hgseries
    (fun j => normalized_tail_bound hx hxhi hw k hξ hz g hg j)
  simpa only [ArithmeticA2.tail,div_eq_mul_inv] using hb

end
end Erdos513.CurvatureSymmetricNormalized
