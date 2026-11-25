/- Actual product-sector refinement of the two-circle comparison.
Section 11/Table A4, Hexagon2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticA3Analytic
import Erdos513.CurvatureProductSectors
import Erdos513.ArithmeticA4

namespace Erdos513.ArithmeticA4Analytic
open CurvatureProfiles CurvatureSymmetric CurvatureSymmetricNormalized
open CurvatureProductSectors ArithmeticSectorSupport ArithmeticRows ArithmeticA4
open scoped BigOperators
noncomputable section

theorem first_cross (j : ℕ) (hj : 1≤j) (hj3 : j≤3) :
    0<cross ((chi (3/5)^2)^j) ((chi 1^2)^j) := by
  interval_cases j <;> norm_num [cross_eq,chi,pow_succ,Complex.mul_re,Complex.mul_im]

theorem real_pair_lower {w : Curvatures} (hw : boundedBy w radius)
    (hphase : ∀ j,∃ s : ℝ,s∈Set.Icc (3/5) 1 ∧ w j=(‖w j‖:ℂ)*(chi s)^2)
    (k : ℤ) (M : ℕ → ℤ → ℂ) (x t : ℝ) (n : ℕ) (hn : 1≤n) :
    -(radius^Theta.triangular (n-1)*adverse M x t (n+1))≤
      (coefficient w k radius (chi t) n*ArithmeticA3.factor M x (n+1)).re := by
  have hR : 0<radius := by norm_num [radius,ArithmeticA3.radius]
  by_cases hsmall : n+1≤3
  · have hn' : n=1 ∨ n=2 := by omega
    have hsector := phase_window_sector (w := w) (by norm_num : (0:ℝ)≤3/5)
      (by norm_num : (1:ℝ)≤1) hphase
    have hdegree : Theta.triangular n≤3 := by rcases hn' with rfl|rfl <;> norm_num [Theta.triangular_eq]
    have hc (j : ℕ) (hj : 1≤j) (hjt : j≤Theta.triangular n) := first_cross j hj (hjt.trans hdegree)
    have h := real_coefficient_pair_lower (m := 0) (by norm_num) hR
      (fun j => norm_nonneg (w j)) hw
      (by simp [norm_pow]) (by simp [norm_pow]) hsector k n hn hc
      (chi t) (ArithmeticA3.factor M x (n+1))
    have hT : Theta.triangular n≠0 := by have := Theta.le_triangular n; omega
    rw [zero_div,zero_pow hT] at h
    have hl : (chi (3/5)^2)^Theta.triangular n=leftRay (n+1) := by
      rcases hn' with rfl|rfl <;> norm_num [leftRay,Theta.triangular_eq,← pow_mul]
    have hr : (chi 1^2)^Theta.triangular n=rightRay (n+1) := by
      rcases hn' with rfl|rfl <;> norm_num [rightRay,Theta.triangular_eq,← pow_mul]
    rw [hl,hr] at h
    simpa only [adverse,if_pos hsmall] using h
  · rw [adverse,if_neg hsmall]
    have hc := norm_coefficient_le hR hw k (norm_chi t) n
    simpa only [neg_mul] using ArithmeticA1Analytic.real_pair_lower hc
      (D := ArithmeticA3.factor M x (n+1))

theorem rowLower_le_cap {w : Curvatures} {x t : ℝ}
    (hw : boundedBy w radius) (hcap : ∀ k y, ‖profile w k y‖≤cap)
    (hphase : ∀ j,∃ s : ℝ,s∈Set.Icc (3/5) 1 ∧ w j=(‖w j‖:ℂ)*(chi s)^2)
    (k : ℤ) (hx : x∈Set.Icc 0 radius) (hu : w (k-1)=(x:ℂ)*(chi t)^2)
    (rows : List Row) (hr : Valid rows) : rowLower rows x t≤cap := by
  have hR : 0<radius := by norm_num [radius,ArithmeticA3.radius]
  have hR1 : radius<1 := by norm_num [radius,ArithmeticA3.radius]
  have hRhi : radius≤17/25 := by norm_num [radius,ArithmeticA3.radius]
  have hp (g : ℕ) (hg : g≤1) (z : ℂ) (hz : ‖z‖=1) :
      ‖ArithmeticFixedRows.polynomial (coefficient w k radius (chi t)) radius x 6 g z‖≤
        cap+ArithmeticA3.tail := by
    have h0 := norm_virtualSymmetric_le hR hR1 hw hcap k g (norm_chi t) hz
    have h1 := CurvatureSymmetricFixed.norm_virtual_sub_polynomial_le
      hR hRhi hw hx k (norm_chi t) hz hu g hg
    change ‖virtualSymmetric w k (chi t) radius g z-
      ArithmeticFixedRows.polynomial (coefficient w k radius (chi t)) radius x 6 g z‖≤ArithmeticA3.tail at h1
    have he : ArithmeticFixedRows.polynomial (coefficient w k radius (chi t)) radius x 6 g z=
      virtualSymmetric w k (chi t) radius g z-
        (virtualSymmetric w k (chi t) radius g z-
          ArithmeticFixedRows.polynomial (coefficient w k radius (chi t)) radius x 6 g z) := by ring
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add h0 h1)
  have havg := ArithmeticGroupedRows.average_re_le rows hr.1
    (ArithmeticFixedRows.polynomial (coefficient w k radius (chi t)) radius x 6)
    (fun r hmem => hp r.group (hr.2 r hmem) (sample r.point) (norm_sample _))
  rw [show radius=ArithmeticA3.radius from rfl,
    ArithmeticA3Analytic.average_polynomial_six] at havg
  have hRe (f : Fin 5 → ℂ) : (∑ i,f i).re=∑ i,(f i).re := by
    change (Complex.reAddGroupHom (∑ i,f i))=∑ i,Complex.reAddGroupHom (f i)
    exact map_sum Complex.reAddGroupHom f Finset.univ
  rw [Complex.add_re,hRe] at havg
  have hterm (i : Fin 5) :
      -(radius^((i.val+1)*i.val/2)*adverse (moment rows) x t (i.val+2))≤
        (coefficient w k radius (chi t) (i.val+1)*
          ArithmeticA3.factor (moment rows) x (i.val+2)).re := by
    simpa [Theta.triangular_eq,Nat.mul_comm,Nat.add_assoc] using
      real_pair_lower hw hphase k (moment rows) x t (i.val+1) (by omega)
  have hsum := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 5))) => hterm i)
  rw [Finset.sum_neg_distrib] at hsum
  unfold rowLower lower
  change _≤cap
  dsimp only [radius] at hsum ⊢
  linarith

end
end Erdos513.ArithmeticA4Analytic
