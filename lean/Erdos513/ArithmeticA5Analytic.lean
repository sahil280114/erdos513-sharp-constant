/-
The complete actual-profile interpretation of the corrected A5 rows.
Section 11/Table A5 of Howe--Huffman--Kohlmeyer--Kruer,
Hexagon 2611.00583v1. Prepared with AI assistance.
-/
import Erdos513.ArithmeticA5Series
import Erdos513.ArithmeticA5Virtual
import Erdos513.ArithmeticA4Analytic

namespace Erdos513.ArithmeticA5Analytic
open CurvatureProfiles CurvatureSymmetric CurvatureProductSectors
open ArithmeticRows ArithmeticSectorSupport ArithmeticA5 ArithmeticA5Rows
open scoped BigOperators
noncomputable section

theorem norm_normalizedOutward_le {w : Curvatures} (hw : boundedBy w radius)
    (k : ℤ) (n : ℕ) : ‖normalizedOutward w k radius n‖≤1 := by
  have hR : 0<radius := by norm_num [radius,ArithmeticA3.radius]
  rw [normalizedOutward,norm_scale hR]
  exact (div_le_one (pow_pos hR _)).mpr (norm_outwardMean_le hR.le hw k n)

theorem real_pair_lower {w : Curvatures} (hw : boundedBy w radius)
    (hphase : ∀ j,∃ s : ℝ,s∈Set.Icc (3/5) 1 ∧ w j=(‖w j‖:ℂ)*(chi s)^2)
    (k : ℤ) (M : ℕ → ℤ → ℂ) (σ x t : ℝ) (n : ℕ) (hn : 2≤n) :
    -adverse M σ x t n≤
      (normalizedOutward w k radius (n-1)*correctedFactor M σ x t n).re := by
  have hR : 0<radius := by norm_num [radius,ArithmeticA3.radius]
  by_cases hsmall : n≤3
  · have hdegree : Theta.triangular (n-1)≤3 := by
      interval_cases n <;> norm_num [Theta.triangular_eq]
    have hc (j : ℕ) (hj : 1≤j) (hjt : j≤Theta.triangular (n-1)) :=
      ArithmeticA4Analytic.first_cross j hj (hjt.trans hdegree)
    have hs := phase_window_sector (w := w) (by norm_num : (0:ℝ)≤3/5)
      (by norm_num : (1:ℝ)≤1) hphase
    have h := normalizedOutward_support (m := 0) (by norm_num) hR
      (fun j => norm_nonneg (w j)) hw (by simp [norm_pow]) (by simp [norm_pow])
      hs k (n-1) (by omega) hc (-star (correctedFactor M σ x t n))
    have hT : Theta.triangular (n-1)≠0 := by
      have := Theta.le_triangular (n-1)
      omega
    have hl : (chi (3/5)^2)^Theta.triangular (n-1)=ArithmeticA4.leftRay n := by
      interval_cases n <;> norm_num [ArithmeticA4.leftRay,Theta.triangular_eq,←pow_mul]
    have hr : (chi 1^2)^Theta.triangular (n-1)=ArithmeticA4.rightRay n := by
      interval_cases n <;> norm_num [ArithmeticA4.rightRay,Theta.triangular_eq,←pow_mul]
    rw [adverse_dot,zero_div,zero_pow hT,hl,hr] at h
    simpa only [adverse,if_pos hsmall,neg_neg] using neg_le_neg h
  · have hc := norm_normalizedOutward_le hw k (n-1)
    have h := ArithmeticA1Analytic.real_pair_lower hc
      (D := correctedFactor M σ x t n)
    simpa [adverse,hsmall,correctedFactor,show n≠2 by omega,norm_mul,norm_pow] using h

theorem corrected_polynomial_average_le {w : Curvatures} (hw : boundedBy w radius)
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,1/10≤‖w j‖)
    (hphase : ∀ j,∃ s : ℝ,s∈Set.Icc (3/5) 1 ∧ w j=(‖w j‖:ℂ)*(chi s)^2)
    (k : ℤ) {x t : ℝ} (hx : x∈Set.Icc 0 radius)
    (hu : w (k-1)=(x:ℂ)*(chi t)^2) (rows : List Row) (hr : Valid rows) :
    (ArithmeticGroupedRows.average rows
      (ArithmeticA5Rows.polynomial (actualCoefficients w k (chi t)) x 6)).re-
      cap*mass rows 2*(normalizedOutward w k radius 1*correctionDirection).re+
      cap*(1-slack)*mass rows 2≤cap+tail := by
  apply corrected_average_le rows hr.1
  intro r hmem
  have he := ArithmeticA5Series.norm_virtual_sub_polynomial_le hw k hx
    (norm_chi t) (norm_sample r.point) hu r.group (hr.2 r hmem)
  have hd := Complex.re_le_norm (star (sample r.direction)*
    (ArithmeticA5Rows.polynomial (actualCoefficients w k (chi t)) x 6 r.group (sample r.point)-
      virtualSymmetric w k (chi t) radius r.group (sample r.point)))
  simp only [norm_mul,norm_star,norm_sample,one_mul] at hd
  rw [norm_sub_rev] at he
  rw [mul_sub,Complex.sub_re] at hd
  by_cases hg : r.group=2
  · rw [if_pos hg]
    have hc := ArithmeticA5Virtual.corrected_row_le_cap hw hcap hlo hphase k
      (norm_chi t) (norm_sample r.point) (norm_sample r.direction)
    rw [hg] at he hd ⊢
    linarith
  · rw [if_neg hg,sub_zero]
    have hc := norm_virtualSymmetric_le
      (by norm_num [radius,ArithmeticA3.radius] : 0<radius)
      (by norm_num [radius,ArithmeticA3.radius] : radius<1)
      hw hcap k r.group (norm_chi t) (norm_sample r.point)
    have hh := Complex.re_le_norm (star (sample r.direction)*
      virtualSymmetric w k (chi t) radius r.group (sample r.point))
    simp only [norm_mul,norm_star,norm_sample,one_mul] at hh
    linarith

theorem corrected_polynomial_average_eq (rows : List Row) (w : Curvatures)
    (k : ℤ) (x t : ℝ) :
    (ArithmeticGroupedRows.average rows
      (ArithmeticA5Rows.polynomial (actualCoefficients w k (chi t)) x 6)).re-
      cap*mass rows 2*(normalizedOutward w k radius 1*correctionDirection).re+
      cap*(1-slack)*mass rows 2=
    (mean (moment rows)+chi t*factor (moment rows) x 1).re+cap*(1-slack)*mass rows 2+
      ∑ i : Fin 5,(normalizedOutward w k radius (i.val+1)*
        correctedFactor (moment rows) (mass rows 2) x t (i.val+2)).re := by
  rw [average_polynomial_six]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,actualCoefficients,
    correctedFactor,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im]
  norm_num
  ring

/-- No row is accepted as an oracle: this is the bound on the actual
three-circle profile, with the full infinite tail and depth-two correction. -/
theorem rowLower_le_cap {w : Curvatures} (hw : boundedBy w radius)
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,1/10≤‖w j‖)
    (hphase : ∀ j,∃ s : ℝ,s∈Set.Icc (3/5) 1 ∧ w j=(‖w j‖:ℂ)*(chi s)^2)
    (k : ℤ) {x t : ℝ} (hx : x∈Set.Icc 0 radius)
    (hu : w (k-1)=(x:ℂ)*(chi t)^2) (rows : List Row) (hr : Valid rows) :
    rowLower rows x t≤cap := by
  have h := corrected_polynomial_average_le hw hcap hlo hphase k hx hu rows hr
  rw [corrected_polynomial_average_eq] at h
  have hl := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 5))) =>
    real_pair_lower hw hphase k (moment rows) (mass rows 2) x t (i.val+2) (by omega))
  simp only [show ∀ i : Fin 5,i.val+2-1=i.val+1 from fun i => by omega,
    Finset.sum_neg_distrib] at hl
  unfold rowLower lower
  linarith

end
end Erdos513.ArithmeticA5Analytic
