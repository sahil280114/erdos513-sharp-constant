/-
Exact natural-index series and the A1 uniform tail for the reflected average
of actual bilateral profiles. Section11, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.CurvaturePairProducts

namespace Erdos513.CurvatureSymmetricSeries

open CurvatureProfiles CurvatureLaurent CurvatureSymmetric CurvaturePairProducts

noncomputable section

def term (w : Curvatures) (k : ℤ) (x : ℝ) (ξ z : ℂ) (n : ℕ) : ℂ :=
  outwardMean w k n*ξ^(n+1)*((z⁻¹)^(n+1)+(x:ℂ)^(n+1)*z^(n+1))

def truncation (w : Curvatures) (k : ℤ) (x : ℝ) (ξ z : ℂ) (N : ℕ) : ℂ :=
  1+∑ n ∈ Finset.range N, term w k x ξ z n

theorem hasSum_terms {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ)
    (x : ℝ) (ξ z : ℂ) :
    HasSum (term w k x ξ z)
      (((x:ℂ)*ξ*z)*outwardSeries w k ((x:ℂ)*ξ*z)+
        (ξ/z)*outwardSeries w k (ξ/z)) := by
  have ha := (summable_powerSeries hR hR1 (norm_outwardMean_le hR.le hw k)
    ((x:ℂ)*ξ*z)).hasSum.mul_left ((x:ℂ)*ξ*z)
  have hb := (summable_powerSeries hR hR1 (norm_outwardMean_le hR.le hw k)
    (ξ/z)).hasSum.mul_left (ξ/z)
  rw [outwardSeries_eq_powerSeries hR hR1 hw k,
    outwardSeries_eq_powerSeries hR hR1 hw k]
  convert ha.add hb using 1
  · funext n
    simp only [term,mul_pow,div_pow,pow_succ,inv_pow,div_eq_mul_inv]
    ring
  · rfl

theorem symmetric_eq_series {w : Curvatures} {R x : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ)
    {ξ z : ℂ} (hξ : ξ≠0) (hz : z≠0) (hu : w (k-1)=(x:ℂ)*ξ^2) :
    symmetric w k ξ z=1+∑' n, term w k x ξ z n := by
  rw [(hasSum_terms hR hR1 hw k x ξ z).tsum_eq,symmetric_formula hR hR1 hw k hξ hz hu]
  ring

theorem norm_term_le_two {w : Curvatures} (k : ℤ) {x : ℝ} (hx : x ∈ Set.Icc 0 1)
    {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1) (n : ℕ) :
    ‖term w k x ξ z n‖ ≤ 2*‖outwardMean w k n‖ := by
  have hh := norm_add_le ((z⁻¹)^(n+1)) ((x:ℂ)^(n+1)*z^(n+1))
  simp only [norm_pow,norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hx.1,hz,inv_one,one_pow,mul_one] at hh
  have hp : x^(n+1) ≤ 1 := pow_le_one₀ hx.1 hx.2
  rw [term,norm_mul,norm_mul,norm_pow,hξ,one_pow,mul_one]
  nlinarith [norm_nonneg (outwardMean w k n)]

theorem term_tail_bound {w : Curvatures} {P ρ : ℝ} (hP : 0 ≤ P) (hP1 : P ≤ 1)
    (hρ : 0 ≤ ρ) (k : ℤ)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖outwardMean w k n‖ ≤ ρ*P^(n^2/4))
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1)
    (j : ℕ) :
    ‖term w k x ξ z (j+6)‖ ≤ (2*ρ*P^9)*(P^3)^j := by
  have h0 := norm_term_le_two (w := w) k hx hξ hz (j+6)
  have h1 := hb (j+6) (by omega)
  have h2 := pair_power_tail_le hP hP1 j
  calc
    _ ≤ 2*(ρ*P^((j+6)^2/4)) := h0.trans (by gcongr)
    _ ≤ 2*(ρ*(P^9*(P^3)^j)) := by gcongr
    _ = _ := by ring

theorem norm_symmetric_sub_truncation_six_le {w : Curvatures} {R P ρ x : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hP : 0 ≤ P) (hP1 : P<1) (hρ : 0 ≤ ρ) (k : ℤ)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖outwardMean w k n‖ ≤ ρ*P^(n^2/4))
    (hx : x ∈ Set.Icc 0 1) {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1)
    (hu : w (k-1)=(x:ℂ)*ξ^2) :
    ‖symmetric w k ξ z-truncation w k x ξ z 6‖ ≤ 2*ρ*P^9/(1-P^3) := by
  have hξ0 : ξ≠0 := norm_ne_zero_iff.mp (by rw [hξ]; norm_num)
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hs := (hasSum_terms hR hR1 hw k x ξ z).summable
  have ht := hs.sum_add_tsum_nat_add 6
  rw [symmetric_eq_series hR hR1 hw k hξ0 hz0 hu,truncation,← ht]
  have he : (1:ℂ)+((∑ n ∈ Finset.range 6,term w k x ξ z n)+
      ∑' j,term w k x ξ z (j+6))-
      (1+∑ n ∈ Finset.range 6,term w k x ξ z n)=∑' j,term w k x ξ z (j+6) := by ring
  rw [he]
  have hp3 : P^3<1 := pow_lt_one₀ hP hP1 (by omega)
  have hg := (hasSum_geometric_of_lt_one (pow_nonneg hP 3) hp3).mul_left (2*ρ*P^9)
  have hh := norm_tsum_le_tsum_norm ((summable_nat_add_iff 6).2 hs).norm
  apply hh.trans
  calc
    _ ≤ ∑' j, (2*ρ*P^9)*(P^3)^j := by
      exact ((summable_nat_add_iff 6).2 hs).norm.tsum_le_tsum
        (fun j => term_tail_bound hP hP1.le hρ k hb hx hξ hz j) hg.summable
    _ = _ := by rw [hg.tsum_eq]; ring

end
end Erdos513.CurvatureSymmetricSeries
