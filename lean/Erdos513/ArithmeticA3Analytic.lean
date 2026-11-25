/- Actual fixed-radius two-circle comparison for Table A3.
Section 11, Hexagon2611.00583v1. Prepared with AI assistance. -/
import Erdos513.CurvatureSymmetricFixed
import Erdos513.ArithmeticA1Analytic
import Erdos513.ArithmeticA3

namespace Erdos513.ArithmeticA3Analytic
open CurvatureProfiles CurvatureSymmetric CurvatureSymmetricNormalized
open ArithmeticRows ArithmeticA3
open scoped BigOperators
noncomputable section

theorem factor_eq (M : ℕ → ℤ → ℂ) (x : ℝ) (n : ℕ) :
    ArithmeticFixedRows.factor M radius x n=factor M x n := by
  unfold ArithmeticFixedRows.factor factor
  ring

theorem average_polynomial_six (rows : List Row) (w : Curvatures) (k : ℤ)
    (x : ℝ) (ξ : ℂ) :
    ArithmeticGroupedRows.average rows
      (ArithmeticFixedRows.polynomial (coefficient w k radius ξ) radius x 6)=
      (moment rows 0 0+(radius:ℂ)*moment rows 1 0+ξ*factor (moment rows) x 1)+
        ∑ i : Fin 5,coefficient w k radius ξ (i.val+1)*factor (moment rows) x (i.val+2) := by
  rw [ArithmeticFixedRows.average_polynomial,show (6:ℕ)=5+1 by omega,Finset.sum_range_succ']
  simp only [coefficient_zero,zero_add,Nat.add_assoc,Nat.reduceAdd,factor_eq]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ =>
    coefficient w k radius ξ (n+1)*factor (moment rows) x (n+2)) 5]
  ring

theorem rowLower_le_cap {w : Curvatures} {x t : ℝ}
    (hw : boundedBy w radius) (hcap : ∀ k y, ‖profile w k y‖ ≤ cap) (k : ℤ)
    (hx : x∈Set.Icc 0 radius) (hu : w (k-1)=(x:ℂ)*(chi t)^2)
    (rows : List Row) (hr : Valid rows) : rowLower rows x t ≤ cap := by
  have hR : 0<radius := by norm_num [radius]
  have hR1 : radius<1 := by norm_num [radius]
  have hRhi : radius≤17/25 := by norm_num [radius]
  have hp (g : ℕ) (hg : g≤1) (z : ℂ) (hz : ‖z‖=1) :
      ‖ArithmeticFixedRows.polynomial (coefficient w k radius (chi t)) radius x 6 g z‖ ≤
        cap+tail := by
    have h0 := norm_virtualSymmetric_le hR hR1 hw hcap k g (norm_chi t) hz
    have h1 := CurvatureSymmetricFixed.norm_virtual_sub_polynomial_le
      hR hRhi hw hx k (norm_chi t) hz hu g hg
    change ‖virtualSymmetric w k (chi t) radius g z-
      ArithmeticFixedRows.polynomial (coefficient w k radius (chi t)) radius x 6 g z‖≤tail at h1
    calc
      _ = ‖virtualSymmetric w k (chi t) radius g z-
          (virtualSymmetric w k (chi t) radius g z-
            ArithmeticFixedRows.polynomial (coefficient w k radius (chi t)) radius x 6 g z)‖ := by
              congr 1; ring
      _ ≤ ‖virtualSymmetric w k (chi t) radius g z‖+
          ‖virtualSymmetric w k (chi t) radius g z-
            ArithmeticFixedRows.polynomial (coefficient w k radius (chi t)) radius x 6 g z‖ :=
        norm_sub_le _ _
      _ ≤ cap+tail := add_le_add h0 h1
  have havg := ArithmeticGroupedRows.average_re_le rows hr.1
    (ArithmeticFixedRows.polynomial (coefficient w k radius (chi t)) radius x 6)
    (fun r hmem => hp r.group (hr.2 r hmem) (sample r.point) (norm_sample _))
  rw [average_polynomial_six] at havg
  have hRe (f : Fin 5 → ℂ) : (∑ i,f i).re=∑ i,(f i).re := by
    change (Complex.reAddGroupHom (∑ i,f i))=∑ i,Complex.reAddGroupHom (f i)
    exact map_sum Complex.reAddGroupHom f Finset.univ
  rw [Complex.add_re,hRe] at havg
  have hterm (i : Fin 5) :
      -(radius^((i.val+1)*i.val/2)*‖factor (moment rows) x (i.val+2)‖) ≤
        (coefficient w k radius (chi t) (i.val+1)*factor (moment rows) x (i.val+2)).re := by
    have hc : ‖coefficient w k radius (chi t) (i.val+1)‖ ≤ radius^((i.val+1)*i.val/2) := by
      simpa [Theta.triangular_eq,Nat.mul_comm] using
        norm_coefficient_le hR hw k (norm_chi t) (i.val+1)
    simpa only [neg_mul] using ArithmeticA1Analytic.real_pair_lower hc
      (D := factor (moment rows) x (i.val+2))
  have hsum := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 5))) => hterm i)
  rw [Finset.sum_neg_distrib] at hsum
  unfold rowLower lower
  linarith

end
end Erdos513.ArithmeticA3Analytic
