/- The general virtual-depth tail used in Tables A9--A11 and K.
Section 11, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.CurvatureSymmetricSeries

namespace Erdos513.CurvatureVirtualTail
open CurvatureProfiles CurvatureSymmetric CurvatureSymmetricSeries
noncomputable section

theorem triangular_sub_depth (n g : ℕ) (hgn : g≤n) :
    Theta.triangular n+Theta.triangular g=
      Theta.triangular (n-g)+g*(n+1) := by
  have h := Nat.sub_add_cancel hgn
  nlinarith [Theta.two_mul_triangular n,Theta.two_mul_triangular g,
    Theta.two_mul_triangular (n-g)]

theorem scaled_term_bound {w : Curvatures} {R : ℝ} (hR : 0<R)
    (hw : boundedBy w R) (k : ℤ) {x : ℝ} (hx : x∈Set.Icc 0 R)
    {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1) (n g : ℕ) (hgn : g≤n) :
    ‖(R:ℂ)^Theta.triangular g*term w k x ξ ((R:ℂ)^g*z) n‖≤
      R^Theta.triangular (n-g)*(1+R^((2*g+1)*(n+1))) := by
  have hmean := norm_outwardMean_le hR.le hw k n
  have hsum := norm_add_le ((((R:ℂ)^g*z)⁻¹)^(n+1))
    ((x:ℂ)^(n+1)*((R:ℂ)^g*z)^(n+1))
  simp only [norm_mul,norm_pow,norm_inv,hz,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,abs_of_nonneg hx.1] at hsum
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,
    term,norm_mul,norm_mul,norm_pow,hξ,one_pow,mul_one]
  calc
    _ ≤ R^Theta.triangular g*(R^Theta.triangular n*
        ((R^g)⁻¹^(n+1)+x^(n+1)*(R^g)^(n+1))) := by gcongr
    _ ≤ R^Theta.triangular g*(R^Theta.triangular n*
        ((R^g)⁻¹^(n+1)+R^(n+1)*(R^g)^(n+1))) := by
      gcongr <;> first | exact hx.1 | exact hx.2
    _ = _ := by
      rw [←mul_assoc,←pow_add,add_comm (Theta.triangular g),
        triangular_sub_depth n g hgn,pow_add,inv_pow,←pow_mul]
      have hpow : R^((2*g+1)*(n+1))=R^(g*(n+1))*R^(g*(n+1))*R^(n+1) := by
        rw [←pow_add,←pow_add]
        congr 1
        ring
      rw [hpow]
      field_simp

theorem tail_term_bound {w : Curvatures} {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hw : boundedBy w R) (k : ℤ) {x : ℝ} (hx : x∈Set.Icc 0 R)
    {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1)
    (N K j g : ℕ) (hgK : g≤K) (hKN : K≤N) :
    ‖(R:ℂ)^Theta.triangular g*term w k x ξ ((R:ℂ)^g*z) (j+N)‖≤
      (2*R^Theta.triangular (N-K))*(R^(N+1-K))^j := by
  have ht := scaled_term_bound hR hw k hx hξ hz (j+N) g (by omega)
  have hp : R^((2*g+1)*(j+N+1))≤1 := pow_le_one₀ hR.le hR1
  have htri : Theta.triangular (N-K)+(N+1-K)*j≤Theta.triangular (j+N-g) := by
    have h := CurvatureProfiles.triangular_add_lower (N-K) (j+(K-g))
    rw [show N-K+(j+(K-g))=j+N-g by omega] at h
    have hmul := Nat.mul_le_mul_left (N-K+1) (show j≤j+(K-g) by omega)
    have he : N-K+1=N+1-K := by omega
    rw [he] at h hmul
    omega
  calc
    _ ≤ 2*R^Theta.triangular (j+N-g) := ht.trans (by nlinarith [pow_nonneg hR.le (Theta.triangular (j+N-g))])
    _ ≤ 2*R^(Theta.triangular (N-K)+(N+1-K)*j) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hR.le hR1 htri) (by norm_num)
    _ = _ := by rw [pow_add,pow_mul]; ring

/-- The exact source allowance, valid at every depth up to K. -/
theorem norm_virtual_sub_truncation_le {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ)
    {x : ℝ} (hx : x∈Set.Icc 0 R) {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1)
    (hu : w (k-1)=(x:ℂ)*ξ^2) (N K g : ℕ) (hgK : g≤K) (hKN : K≤N) :
    ‖virtualSymmetric w k ξ R g z-
      (R:ℂ)^Theta.triangular g*truncation w k x ξ ((R:ℂ)^g*z) N‖≤
      2*R^Theta.triangular (N-K)/(1-R^(N+1-K)) := by
  have hξ0 : ξ≠0 := norm_ne_zero_iff.mp (by rw [hξ]; norm_num)
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hR0 : (R:ℂ)≠0 := by exact_mod_cast hR.ne'
  have hy : (R:ℂ)^g*z≠0 := mul_ne_zero (pow_ne_zero _ hR0) hz0
  have hs := (hasSum_terms hR hR1 hw k x ξ ((R:ℂ)^g*z)).summable
  have he := hs.sum_add_tsum_nat_add N
  have heq : virtualSymmetric w k ξ R g z-
      (R:ℂ)^Theta.triangular g*truncation w k x ξ ((R:ℂ)^g*z) N=
      ∑' j,(R:ℂ)^Theta.triangular g*term w k x ξ ((R:ℂ)^g*z) (j+N) := by
    rw [virtualSymmetric,symmetric_eq_series hR hR1 hw k hξ0 hy hu,
      truncation,←he,tsum_mul_left]
    ring
  rw [heq]
  have hgseries := (hasSum_geometric_of_lt_one (pow_nonneg hR.le (N+1-K))
    (pow_lt_one₀ hR.le hR1 (by omega : N+1-K≠0))).mul_left (2*R^Theta.triangular (N-K))
  have hb := tsum_of_norm_bounded hgseries
    (fun j => tail_term_bound hR hR1.le hw k hx hξ hz N K j g hgK hKN)
  simpa only [div_eq_mul_inv] using hb

end
end Erdos513.CurvatureVirtualTail
