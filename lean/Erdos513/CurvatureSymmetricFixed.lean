/- Actual fixed-radius two-circle infinite series, including x=0.
Section 11/Table A3, Hexagon2611.00583v1. Prepared with AI assistance. -/
import Erdos513.CurvatureSymmetricNormalized
import Erdos513.ArithmeticFixedRows

namespace Erdos513.CurvatureSymmetricFixed
open CurvatureProfiles CurvatureSymmetric CurvatureSymmetricSeries
open CurvatureSymmetricNormalized
open ArithmeticFixedRows
noncomputable section

theorem basis_zero (R x : ℝ) (n : ℕ) (z : ℂ) :
    basis R x (n+1) 0 z=(R:ℂ)^n*((z⁻¹)^(n+1)+(x:ℂ)^(n+1)*z^(n+1)) := by
  simp only [basis,Nat.add_sub_cancel,zpow_neg,zpow_natCast,inv_pow,ite_true,
    Nat.zero_ne_one,ite_false,mul_zero,add_zero]

theorem basis_one (R x : ℝ) (n : ℕ) (z : ℂ) :
    basis R x (n+1) 1 z=(z⁻¹)^(n+1)+
      ((R:ℂ)^(2*(n+1))*(x:ℂ)^(n+1))*z^(n+1) := by
  simp only [basis,zpow_neg,zpow_natCast,inv_pow,ite_true,Nat.one_ne_zero,
    ite_false,mul_zero,zero_add,add_zero]

theorem term_zero {w : Curvatures} (k : ℤ) {R : ℝ} (hR : R≠0)
    (x : ℝ) (ξ z : ℂ) (n : ℕ) :
    coefficient w k R ξ n*basis R x (n+1) 0 z=term w k x ξ z n := by
  have hR' : (R:ℂ)≠0 := by exact_mod_cast hR
  rw [basis_zero]
  simp only [coefficient,term]
  field_simp

theorem term_one {w : Curvatures} (k : ℤ) {R : ℝ} (hR : R≠0)
    (x : ℝ) (ξ z : ℂ) (n : ℕ) :
    coefficient w k R ξ n*basis R x (n+1) 1 z=
      (R:ℂ)*term w k x ξ ((R:ℂ)*z) n := by
  have hR' : (R:ℂ)≠0 := by exact_mod_cast hR
  rw [basis_one]
  simp only [coefficient,term,mul_inv_rev,mul_pow,pow_add,pow_mul,pow_one,inv_pow]
  field_simp
  ring

theorem hasSum_fixed {w : Curvatures} {R x : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ)
    {ξ z : ℂ} (hξ : ξ≠0) (hz : z≠0) (hu : w (k-1)=(x:ℂ)*ξ^2)
    (g : ℕ) (hg : g≤1) :
    HasSum (fun n => coefficient w k R ξ n*basis R x (n+1) g z)
      (virtualSymmetric w k ξ R g z-ArithmeticGroupedRows.constant R g) := by
  have hR' : (R:ℂ)≠0 := by exact_mod_cast hR.ne'
  interval_cases g
  · have h := hasSum_terms hR hR1 hw k x ξ z
    convert h using 1
    · funext n
      exact term_zero k hR.ne' x ξ z n
    · simp only [virtualSymmetric,Theta.triangular_zero,pow_zero,one_mul]
      norm_num [ArithmeticGroupedRows.constant]
      rw [symmetric_formula hR hR1 hw k hξ hz hu]
      ring
  · have h := (hasSum_terms hR hR1 hw k x ξ ((R:ℂ)*z)).mul_left (R:ℂ)
    have hs := symmetric_formula hR hR1 hw k hξ (mul_ne_zero hR' hz) hu
    convert h using 1
    · funext n
      exact term_one k hR.ne' x ξ z n
    · simp only [virtualSymmetric,Theta.triangular_succ,Theta.triangular_zero,
        zero_add,pow_one]
      norm_num [ArithmeticGroupedRows.constant]
      rw [hs]
      ring

theorem norm_basis_zero_le_one {R x : ℝ} (hR : R∈Set.Icc 0 (17/25))
    (hx : x∈Set.Icc 0 R) {z : ℂ} (hz : ‖z‖=1) (n : ℕ) (hn : 1≤n) :
    ‖basis R x (n+1) 0 z‖ ≤ 1 := by
  rw [basis_zero,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR.1]
  have h := norm_add_le ((z⁻¹)^(n+1)) ((x:ℂ)^(n+1)*z^(n+1))
  simp only [norm_mul,norm_pow,norm_inv,hz,inv_one,one_pow,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1] at h
  have hp := pow_le_pow_left₀ hx.1 hx.2 (n+1)
  have hR1 : R≤1 := by linarith [hR.2]
  have h0 : R^n≤R := by simpa using pow_le_pow_of_le_one hR.1 hR1 hn
  have h1 : R^(n+1)≤R^2 := pow_le_pow_of_le_one hR.1 hR1 (by omega)
  have h3 : R^3≤(17/25:ℝ)^3 := pow_le_pow_left₀ hR.1 hR.2 3
  have hh : R^n*(1+x^(n+1))≤R*(1+R^2) :=
    mul_le_mul h0 (by linarith) (add_nonneg zero_le_one (pow_nonneg hx.1 _)) hR.1
  have hbound := mul_le_mul_of_nonneg_left h (pow_nonneg hR.1 n)
  nlinarith [hR.2]

theorem norm_basis_one_tail_le {R x : ℝ} (hR : R∈Set.Icc 0 1)
    (hx : x∈Set.Icc 0 R) {z : ℂ} (hz : ‖z‖=1) (n : ℕ) (hn : 6≤n) :
    ‖basis R x (n+1) 1 z‖ ≤ 1+R^21 := by
  rw [basis_one]
  have h := norm_add_le ((z⁻¹)^(n+1))
    (((R:ℂ)^(2*(n+1))*(x:ℂ)^(n+1))*z^(n+1))
  simp only [norm_mul,norm_pow,norm_inv,hz,inv_one,one_pow,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1,abs_of_nonneg hR.1] at h
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 (n+1))
    (pow_nonneg hR.1 (2*(n+1)))
  rw [← pow_add,show 2*(n+1)+(n+1)=3*(n+1) by omega] at hp
  have hq : R^(3*(n+1))≤R^21 := pow_le_pow_of_le_one hR.1 hR.2 (by omega)
  linarith

theorem norm_basis_tail_le {R x : ℝ} (hR : R∈Set.Icc 0 (17/25))
    (hx : x∈Set.Icc 0 R) {z : ℂ} (hz : ‖z‖=1) (n : ℕ) (hn : 6≤n)
    (g : ℕ) (hg : g≤1) : ‖basis R x (n+1) g z‖ ≤ 1+R^21 := by
  interval_cases g
  · exact (norm_basis_zero_le_one hR hx hz n (by omega)).trans
      (by linarith [pow_nonneg hR.1 21])
  · exact norm_basis_one_tail_le ⟨hR.1,by linarith [hR.2]⟩ hx hz n hn

theorem fixed_tail_bound {w : Curvatures} {R x : ℝ}
    (hR : 0<R) (hRhi : R≤17/25) (hw : boundedBy w R) (hx : x∈Set.Icc 0 R)
    (k : ℤ) {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1)
    (g : ℕ) (hg : g≤1) (j : ℕ) :
    ‖coefficient w k R ξ (j+6)*basis R x (j+6+1) g z‖ ≤
      ((1+R^21)*R^15)*(R^6)^j := by
  have hR1 : R≤1 := by linarith
  have ha := norm_coefficient_le hR hw k hξ (j+6)
  have hb := norm_basis_tail_le ⟨hR.le,hRhi⟩ hx hz (j+6) (by omega) g hg
  have ht : 15+6*j≤Theta.triangular (j+6-1) := by
    have h := triangular_add_lower 5 j
    norm_num [Theta.triangular_eq] at h
    simpa only [show j+6-1=5+j by omega,Theta.triangular_eq] using h
  have hp : R^Theta.triangular (j+6-1)≤R^(15+6*j) := pow_le_pow_of_le_one hR.le hR1 ht
  rw [norm_mul]
  calc
    _ ≤ R^Theta.triangular (j+6-1)*(1+R^21) :=
      mul_le_mul ha hb (norm_nonneg _) (pow_nonneg hR.le _)
    _ ≤ R^(15+6*j)*(1+R^21) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by rw [pow_add,pow_mul]; ring

theorem norm_virtual_sub_polynomial_le {w : Curvatures} {R x : ℝ}
    (hR : 0<R) (hRhi : R≤17/25) (hw : boundedBy w R) (hx : x∈Set.Icc 0 R)
    (k : ℤ) {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1)
    (hu : w (k-1)=(x:ℂ)*ξ^2) (g : ℕ) (hg : g≤1) :
    ‖virtualSymmetric w k ξ R g z-polynomial (coefficient w k R ξ) R x 6 g z‖ ≤
      ArithmeticA2.tail R := by
  have hR1 : R<1 := by linarith
  have hξ0 : ξ≠0 := norm_ne_zero_iff.mp (by rw [hξ]; norm_num)
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hs := hasSum_fixed hR hR1 hw k hξ0 hz0 hu g hg
  have he := hs.summable.sum_add_tsum_nat_add 6
  rw [hs.tsum_eq] at he
  have hh : virtualSymmetric w k ξ R g z-polynomial (coefficient w k R ξ) R x 6 g z=
      ∑' j,coefficient w k R ξ (j+6)*basis R x (j+6+1) g z := by
    unfold polynomial
    linear_combination -he
  rw [hh]
  have hgseries := (hasSum_geometric_of_lt_one (pow_nonneg hR.le 6)
    (pow_lt_one₀ hR.le hR1 (by omega : (6:ℕ)≠0))).mul_left ((1+R^21)*R^15)
  have hb := tsum_of_norm_bounded hgseries
    (fun j => fixed_tail_bound hR hRhi hw hx k hξ hz g hg j)
  simpa only [ArithmeticA2.tail,div_eq_mul_inv] using hb

end
end Erdos513.CurvatureSymmetricFixed
