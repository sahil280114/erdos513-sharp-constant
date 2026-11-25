/- Actual three-circle expansion and its infinite tail, Table A5.
Source: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticA5Rows
import Erdos513.CurvatureSymmetricSeries

namespace Erdos513.ArithmeticA5Series
open CurvatureProfiles CurvatureSymmetric CurvatureSymmetricSeries
open CurvatureProductSectors ArithmeticA5 ArithmeticA5Rows
open scoped BigOperators
noncomputable section

theorem finite_term (w : Curvatures) (k : ℤ) (x : ℝ) (ξ z : ℂ)
    (n g : ℕ) (hn : n<6) (hg : g≤2) :
    actualCoefficients w k ξ n*ArithmeticA5Rows.basis x (n+1) g z=
      (radius:ℂ)^Theta.triangular g*term w k x ξ ((radius:ℂ)^g*z) n := by
  interval_cases g <;> interval_cases n <;>
    simp [actualCoefficients,normalizedOutward,scale,ArithmeticA5Rows.basis,
      term,triangular,Theta.triangular_eq,zpow_neg,
      radius,ArithmeticA3.radius,mul_inv_rev,mul_pow,inv_pow] <;>
    ring

theorem polynomial_eq_truncation (w : Curvatures) (k : ℤ) (x : ℝ) (ξ z : ℂ)
    (g : ℕ) (hg : g≤2) :
    ArithmeticA5Rows.polynomial (actualCoefficients w k ξ) x 6 g z=
      (radius:ℂ)^Theta.triangular g*truncation w k x ξ ((radius:ℂ)^g*z) 6 := by
  have hc : ArithmeticA5Rows.constant g=(radius:ℂ)^Theta.triangular g := by
    interval_cases g <;> norm_num [ArithmeticA5Rows.constant,Theta.triangular_eq]
  rw [ArithmeticA5Rows.polynomial,truncation,mul_add,mul_one,Finset.mul_sum,hc]
  congr 1
  exact Finset.sum_congr rfl (fun n hn => finite_term w k x ξ z n g (Finset.mem_range.mp hn) hg)

theorem triangular_sub_depth (n g : ℕ) (hg : g≤2) (hgn : g≤n) :
    Theta.triangular n+Theta.triangular g=
      Theta.triangular (n-g)+g*(n+1) := by
  interval_cases g
  · simp
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hgn
    simp [Theta.triangular_succ,Nat.add_comm]
    omega
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hgn
    simp [show 2+m=m+1+1 by omega,Theta.triangular_succ]
    omega

theorem scaled_term_bound {w : Curvatures} (hw : boundedBy w radius)
    (k : ℤ) {x : ℝ} (hx : x∈Set.Icc 0 radius)
    {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1)
    (n g : ℕ) (hg : g≤2) (hgn : g≤n) :
    ‖(radius:ℂ)^Theta.triangular g*term w k x ξ ((radius:ℂ)^g*z) n‖≤
      radius^Theta.triangular (n-g)*(1+radius^((2*g+1)*(n+1))) := by
  have hR : 0<radius := by norm_num [radius,ArithmeticA3.radius]
  have hmean := norm_outwardMean_le hR.le hw k n
  have hsum := norm_add_le ((((radius:ℂ)^g*z)⁻¹)^(n+1))
    ((x:ℂ)^(n+1)*((radius:ℂ)^g*z)^(n+1))
  simp only [norm_mul,norm_pow,norm_inv,hz,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,abs_of_nonneg hx.1] at hsum
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,
    term,norm_mul,norm_mul,norm_pow,hξ,one_pow,mul_one]
  calc
    _ ≤ radius^Theta.triangular g*(radius^Theta.triangular n*
        ((radius^g)⁻¹^(n+1)+x^(n+1)*(radius^g)^(n+1))) := by gcongr
    _ ≤ radius^Theta.triangular g*(radius^Theta.triangular n*
        ((radius^g)⁻¹^(n+1)+radius^(n+1)*(radius^g)^(n+1))) := by
      gcongr <;> first | exact hx.1 | exact hx.2
    _ = _ := by
      rw [←mul_assoc,←pow_add,add_comm (Theta.triangular g),
        triangular_sub_depth n g hg hgn,pow_add,inv_pow,←pow_mul]
      have hpow : radius^((2*g+1)*(n+1))=
          radius^(g*(n+1))*radius^(g*(n+1))*radius^(n+1) := by
        rw [←pow_add,←pow_add]
        congr 1
        ring
      rw [hpow]
      field_simp

theorem tail_term_bound {w : Curvatures} (hw : boundedBy w radius)
    (k : ℤ) {x : ℝ} (hx : x∈Set.Icc 0 radius)
    {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1)
    (j g : ℕ) (hg : g≤2) :
    ‖(radius:ℂ)^Theta.triangular g*term w k x ξ ((radius:ℂ)^g*z) (j+6)‖≤
      ((1+radius^35)*radius^10)*(radius^5)^j := by
  have hR : 0≤radius := by norm_num [radius,ArithmeticA3.radius]
  have hR1 : radius≤1 := by norm_num [radius,ArithmeticA3.radius]
  apply (scaled_term_bound hw k hx hξ hz (j+6) g hg (by omega)).trans
  have htri : Theta.triangular (6-g)+5*j≤Theta.triangular (j+6-g) := by
    have h := CurvatureProfiles.triangular_add_lower (6-g) j
    have hbase : 5≤6-g+1 := by omega
    have hmul := Nat.mul_le_mul_right j hbase
    rw [show j+6-g=(6-g)+j by omega]
    omega
  have hp := pow_le_pow_of_le_one hR hR1 htri
  have hq := pow_le_pow_of_le_one hR hR1
    (Nat.mul_le_mul_left (2*g+1) (show 7≤j+6+1 by omega))
  calc
    _ ≤ radius^(Theta.triangular (6-g)+5*j)*(1+radius^((2*g+1)*7)) := by gcongr
    _ = (radius^Theta.triangular (6-g)*(1+radius^((2*g+1)*7)))*(radius^5)^j := by
      rw [pow_add,pow_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      interval_cases g <;> norm_num [radius,ArithmeticA3.radius,Theta.triangular_eq]

theorem norm_virtual_sub_polynomial_le {w : Curvatures} (hw : boundedBy w radius)
    (k : ℤ) {x : ℝ} (hx : x∈Set.Icc 0 radius)
    {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1)
    (hu : w (k-1)=(x:ℂ)*ξ^2) (g : ℕ) (hg : g≤2) :
    ‖virtualSymmetric w k ξ radius g z-
      ArithmeticA5Rows.polynomial (actualCoefficients w k ξ) x 6 g z‖≤tail := by
  have hR : 0<radius := by norm_num [radius,ArithmeticA3.radius]
  have hR1 : radius<1 := by norm_num [radius,ArithmeticA3.radius]
  have hξ0 : ξ≠0 := norm_ne_zero_iff.mp (by rw [hξ]; norm_num)
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hR0 : (radius:ℂ)≠0 := by exact_mod_cast hR.ne'
  have hy : (radius:ℂ)^g*z≠0 := mul_ne_zero (pow_ne_zero _ hR0) hz0
  have hs := (hasSum_terms hR hR1 hw k x ξ ((radius:ℂ)^g*z)).summable
  have he := hs.sum_add_tsum_nat_add 6
  have heq : virtualSymmetric w k ξ radius g z-
      ArithmeticA5Rows.polynomial (actualCoefficients w k ξ) x 6 g z=
      ∑' j,(radius:ℂ)^Theta.triangular g*term w k x ξ ((radius:ℂ)^g*z) (j+6) := by
    rw [polynomial_eq_truncation w k x ξ z g hg,virtualSymmetric,
      symmetric_eq_series hR hR1 hw k hξ0 hy hu,truncation,←he,tsum_mul_left]
    ring
  rw [heq]
  have hgseries := (hasSum_geometric_of_lt_one (pow_nonneg hR.le 5)
    (pow_lt_one₀ hR.le hR1 (by omega : (5:ℕ)≠0))).mul_left ((1+radius^35)*radius^10)
  have hb := tsum_of_norm_bounded hgseries (fun j => tail_term_bound hw k hx hξ hz j g hg)
  simpa only [tail,div_eq_mul_inv] using hb

end
end Erdos513.ArithmeticA5Series
