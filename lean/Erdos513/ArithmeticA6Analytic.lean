/- Actual-profile semantics of the A6--A8 annular-sector rows.
Section 11 of Howe--Huffman--Kohlmeyer--Kruer,
Hexagon 2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticA6Rows
import Erdos513.ArithmeticA6Virtual
import Erdos513.ArithmeticA5Analytic

namespace Erdos513.ArithmeticA6Analytic
open CurvatureProfiles CurvatureSymmetric CurvatureProductSectors
open ArithmeticRows ArithmeticSectorSupport ArithmeticA6 ArithmeticA6Rows
open ArithmeticA5Rows (actualCoefficients)
open scoped BigOperators
noncomputable section

theorem first_cross (j : ℕ) (hj : 1≤j) (hj6 : j≤6) :
    0<cross ((chi (3/5)^2)^j) ((chi (19/25)^2)^j) := by
  interval_cases j <;> norm_num [cross_eq,chi,pow_succ,Complex.mul_re,Complex.mul_im]

theorem real_pair_lower {w : Curvatures} (hw : boundedBy w radius)
    (hlo : ∀ j,3/20≤‖w j‖)
    (hphase : ∀ j,∃ s : ℝ,s∈Set.Icc (3/5) (19/25) ∧ w j=(‖w j‖:ℂ)*(chi s)^2)
    (k : ℤ) (M : ℕ → ℤ → ℂ) (σ x t : ℝ) (n : ℕ) (hn : 2≤n) :
    -adverse M σ x t n≤
      (normalizedOutward w k radius (n-1)*correctedFactor M σ x t n).re := by
  have hR : 0<radius := by norm_num [radius,ArithmeticA5.radius,ArithmeticA3.radius]
  by_cases hsmall : n≤4
  · have hdegree : Theta.triangular (n-1)≤6 := by
      interval_cases n <;> norm_num [Theta.triangular_eq]
    have hc (j : ℕ) (hj : 1≤j) (hjt : j≤Theta.triangular (n-1)) :=
      first_cross j hj (hjt.trans hdegree)
    have hs := phase_window_sector (w := w) (by norm_num : (0:ℝ)≤3/5)
      (by norm_num : (19/25:ℝ)≤1) hphase
    have h := normalizedOutward_support (m := 3/20) (by norm_num) hR
      hlo hw (by simp [norm_pow]) (by simp [norm_pow]) hs k (n-1) (by omega)
      hc (-star (correctedFactor M σ x t n))
    have hl : (chi (3/5)^2)^Theta.triangular (n-1)=leftRay n := by
      interval_cases n <;> norm_num [leftRay,Theta.triangular_eq,←pow_mul]
    have hr : (chi (19/25)^2)^Theta.triangular (n-1)=rightRay n := by
      interval_cases n <;> norm_num [rightRay,Theta.triangular_eq,←pow_mul]
    have hi : ((3/20)/radius)^Theta.triangular (n-1)=innerRadius n := by
      interval_cases n <;> norm_num [radius,ArithmeticA5.radius,ArithmeticA3.radius,
        innerRadius,ArithmeticA5.triangular,Theta.triangular_eq]
    rw [adverse_dot,hi,hl,hr] at h
    simpa only [adverse,if_pos hsmall,neg_neg] using neg_le_neg h
  · have hc := ArithmeticA5Analytic.norm_normalizedOutward_le hw k (n-1)
    have h := ArithmeticA1Analytic.real_pair_lower hc (D := correctedFactor M σ x t n)
    simpa [radius,adverse,hsmall,correctedFactor,show n≠2 by omega,norm_mul,norm_pow] using h

theorem corrected_polynomial_average_le {w : Curvatures} (hw : boundedBy w radius)
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,3/20≤‖w j‖)
    (hphase : ∀ j,∃ s : ℝ,s∈Set.Icc (3/5) (19/25) ∧ w j=(‖w j‖:ℂ)*(chi s)^2)
    (k : ℤ) {x t : ℝ} (hx : x∈Set.Icc 0 radius)
    (hu : w (k-1)=(x:ℂ)*(chi t)^2) (rows : List Row) (hr : Valid rows) :
    (ArithmeticGroupedRows.average rows
      (ArithmeticA6Rows.polynomial (actualCoefficients w k (chi t)) x 6)).re-
      cap*mass rows 3*(normalizedOutward w k radius 1*correctionDirection).re+
      cap*mass rows 3≤cap+tail := by
  apply corrected_average_le rows hr.1
  intro r hmem
  have he := ArithmeticA5Series.norm_virtual_sub_polynomial_le hw k hx
    (norm_chi t) (norm_sample r.point) hu (depth r.group) (depth_le_two (hr.2 r hmem))
  have hd := Complex.re_le_norm (star (sample r.direction)*
    (ArithmeticA6Rows.polynomial (actualCoefficients w k (chi t)) x 6 r.group (sample r.point)-
      virtualSymmetric w k (chi t) radius (depth r.group) (sample r.point)))
  simp only [norm_mul,norm_star,norm_sample,one_mul] at hd
  rw [norm_sub_rev] at he
  rw [mul_sub,Complex.sub_re] at hd
  change ‖ArithmeticA6Rows.polynomial (actualCoefficients w k (chi t)) x 6 r.group (sample r.point)-
    virtualSymmetric w k (chi t) radius (depth r.group) (sample r.point)‖≤tail at he
  by_cases hg : r.group=3
  · rw [if_pos hg]
    have hc := ArithmeticA6Virtual.corrected_row_le_cap hw hcap hlo hphase k
      (norm_chi t) (norm_sample r.point) (norm_sample r.direction)
    simp only [hg,depth,ite_true] at hd he ⊢
    linarith
  · rw [if_neg hg,sub_zero]
    have hc := norm_virtualSymmetric_le
      (by norm_num [radius,ArithmeticA5.radius,ArithmeticA3.radius] : 0<radius)
      (by norm_num [radius,ArithmeticA5.radius,ArithmeticA3.radius] : radius<1)
      hw hcap k (depth r.group) (norm_chi t) (norm_sample r.point)
    have hh := Complex.re_le_norm (star (sample r.direction)*
      virtualSymmetric w k (chi t) radius (depth r.group) (sample r.point))
    simp only [norm_mul,norm_star,norm_sample,one_mul] at hh
    linarith

theorem corrected_polynomial_average_eq (rows : List Row) (w : Curvatures)
    (k : ℤ) (x t : ℝ) :
    (ArithmeticGroupedRows.average rows
      (ArithmeticA6Rows.polynomial (actualCoefficients w k (chi t)) x 6)).re-
      cap*mass rows 3*(normalizedOutward w k radius 1*correctionDirection).re+
      cap*mass rows 3=
    (mean (moment rows)+chi t*factor (moment rows) x 1).re+cap*mass rows 3+
      ∑ i : Fin 5,(normalizedOutward w k radius (i.val+1)*
        correctedFactor (moment rows) (mass rows 3) x t (i.val+2)).re := by
  rw [average_polynomial_six]
  simp only [radius,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,actualCoefficients,
    correctedFactor,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im]
  norm_num
  ring

theorem rowLower_le_cap {w : Curvatures} (hw : boundedBy w radius)
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,3/20≤‖w j‖)
    (hphase : ∀ j,∃ s : ℝ,s∈Set.Icc (3/5) (19/25) ∧ w j=(‖w j‖:ℂ)*(chi s)^2)
    (k : ℤ) {x t : ℝ} (hx : x∈Set.Icc 0 radius)
    (hu : w (k-1)=(x:ℂ)*(chi t)^2) (rows : List Row) (hr : Valid rows) :
    rowLower rows x t≤cap := by
  have h := corrected_polynomial_average_le hw hcap hlo hphase k hx hu rows hr
  rw [corrected_polynomial_average_eq] at h
  have hl := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 5))) =>
    real_pair_lower hw hlo hphase k (moment rows) (mass rows 3) x t (i.val+2) (by omega))
  simp only [show ∀ i : Fin 5,i.val+2-1=i.val+1 from fun i => by omega,
    Finset.sum_neg_distrib] at hl
  unfold rowLower lower
  linarith

end
end Erdos513.ArithmeticA6Analytic
