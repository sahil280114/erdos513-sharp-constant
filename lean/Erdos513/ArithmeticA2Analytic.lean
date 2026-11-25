/-
Exact positive angular averaging of the two actual virtual circles at an
attained curvature maximum. Section 11/Table A2, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.CurvatureSymmetricNormalized
import Erdos513.ArithmeticA1Analytic

namespace Erdos513.ArithmeticA2Analytic

open CurvatureProfiles CurvatureSymmetric CurvatureSymmetricNormalized
open ArithmeticRows ArithmeticGroupedRows ArithmeticA2
open scoped BigOperators
noncomputable section

theorem average_polynomial_six (rows : List Row) (w : Curvatures) (k : ℤ)
    (x : ℝ) (ξ : ℂ) :
    ArithmeticGroupedRows.average rows (polynomial (coefficient w k x ξ) x 6)=
      (moment rows 0 0+(x:ℂ)*moment rows 1 0+ξ*factor (moment rows) x 1)+
        ∑ i : Fin 5,coefficient w k x ξ (i.val+1)*factor (moment rows) x (i.val+2) := by
  rw [average_polynomial,show (6:ℕ)=5+1 by omega,Finset.sum_range_succ']
  simp only [coefficient_zero,zero_add,Nat.add_assoc,Nat.reduceAdd]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ =>
    coefficient w k x ξ (n+1)*factor (moment rows) x (n+2)) 5]
  ring

/-- The A2 lower expression is bounded by the actual profile cap. -/
theorem rowLower_le_cap {w : Curvatures} {x t : ℝ}
    (hx : 0<x) (hxhi : x≤17/25) (hw : boundedBy w x)
    (hcap : ∀ k y, ‖profile w k y‖ ≤ cap) (k : ℤ)
    (hu : w (k-1)=(x:ℂ)*(chi t)^2) (rows : List Row) (hr : Valid rows) :
    rowLower rows x t ≤ cap := by
  have hx1 : x<1 := by linarith
  have hp (g : ℕ) (hg : g≤1) (z : ℂ) (hz : ‖z‖=1) :
      ‖polynomial (coefficient w k x (chi t)) x 6 g z‖ ≤ cap+tail x := by
    have h0 := norm_virtualSymmetric_le hx hx1 hw hcap k g (norm_chi t) hz
    have h1 := norm_virtual_sub_polynomial_le hx hxhi hw k (norm_chi t) hz hu g hg
    calc
      _ = ‖virtualSymmetric w k (chi t) x g z-
          (virtualSymmetric w k (chi t) x g z-
            polynomial (coefficient w k x (chi t)) x 6 g z)‖ := by congr 1; ring
      _ ≤ ‖virtualSymmetric w k (chi t) x g z‖+
          ‖virtualSymmetric w k (chi t) x g z-
            polynomial (coefficient w k x (chi t)) x 6 g z‖ := norm_sub_le _ _
      _ ≤ cap+tail x := add_le_add h0 h1
  have havg := average_re_le rows hr.1
    (polynomial (coefficient w k x (chi t)) x 6)
    (fun r hmem => hp r.group (hr.2 r hmem) (sample r.point) (norm_sample _))
  rw [average_polynomial_six] at havg
  have hRe (f : Fin 5 → ℂ) : (∑ i,f i).re=∑ i,(f i).re := by
    change (Complex.reAddGroupHom (∑ i,f i))=∑ i,Complex.reAddGroupHom (f i)
    exact map_sum Complex.reAddGroupHom f Finset.univ
  rw [Complex.add_re,hRe] at havg
  have hterm (i : Fin 5) :
      -(x^((i.val+1)*i.val/2)*‖factor (moment rows) x (i.val+2)‖) ≤
        (coefficient w k x (chi t) (i.val+1)*factor (moment rows) x (i.val+2)).re := by
    have hc : ‖coefficient w k x (chi t) (i.val+1)‖ ≤ x^((i.val+1)*i.val/2) := by
      simpa [Theta.triangular_eq,Nat.mul_comm] using
        norm_coefficient_le hx hw k (norm_chi t) (i.val+1)
    simpa only [neg_mul] using ArithmeticA1Analytic.real_pair_lower hc
      (D := factor (moment rows) x (i.val+2))
  have hsum := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 5))) => hterm i)
  rw [Finset.sum_neg_distrib] at hsum
  unfold rowLower lower
  linarith

end
end Erdos513.ArithmeticA2Analytic
