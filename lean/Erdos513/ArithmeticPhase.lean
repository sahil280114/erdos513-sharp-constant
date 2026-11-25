/- Coverage of the closed upper unit semicircle by the actual chi(t)^2
parameter with 0≤t≤1. This discharges the phase-domain premise in the first
arithmetic cover. Section11, Hexagon2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticRows
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Erdos513.ArithmeticPhase

open ArithmeticRows
noncomputable section

theorem chi_inverse {a b : ℝ} (ha : 0 ≤ a) (hunit : a^2+b^2=1) :
    chi (b/(1+a))=⟨a,b⟩ := by
  have hn : 1+a≠0 := by positivity
  have hd : 1+(b/(1+a))^2≠0 := by positivity
  apply Complex.ext
  · dsimp [chi]
    field_simp
    linear_combination -(a+1)*hunit
  · dsimp [chi]
    field_simp
    linear_combination -b*hunit

theorem exists_chi_square {u : ℂ} (hu : ‖u‖=1) (him : 0 ≤ u.im) :
    ∃ t : ℝ, t ∈ Set.Icc 0 1 ∧ (chi t)^2=u := by
  have hre : -1 ≤ u.re ∧ u.re ≤ 1 := by
    have h := Complex.abs_re_le_norm u
    rw [hu] at h
    exact abs_le.mp h
  let a := Real.sqrt ((1+u.re)/2)
  let b := Real.sqrt ((1-u.re)/2)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha : a^2=(1+u.re)/2 := Real.sq_sqrt (by linarith)
  have hb : b^2=(1-u.re)/2 := Real.sq_sqrt (by linarith)
  have hab : a^2+b^2=1 := by linarith
  have hnorm : u.re^2+u.im^2=1 := by
    have h := Complex.normSq_eq_norm_sq u
    rw [hu,Complex.normSq_apply] at h
    nlinarith
  have hp : a^2*b^2=((1+u.re)/2)*((1-u.re)/2) := by rw [ha,hb]
  have him' : 2*a*b=u.im := by
    nlinarith [mul_nonneg ha0 hb0,sq_nonneg (2*a*b+u.im)]
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg a]
  let t := b/(1+a)
  have ht : t ∈ Set.Icc 0 1 := by
    refine ⟨div_nonneg hb0 (by positivity),(div_le_one (by positivity : 0<1+a)).mpr ?_⟩
    linarith
  refine ⟨t,ht,?_⟩
  rw [show chi t=⟨a,b⟩ from chi_inverse ha0 hab]
  apply Complex.ext
  · simp only [pow_two, Complex.mul_re]
    change a*a-b*b=u.re
    nlinarith
  · simp only [pow_two, Complex.mul_im]
    change a*b+b*a=u.im
    nlinarith

theorem exists_modulus_chi_square {u : ℂ} (him : 0 ≤ u.im) :
    ∃ t : ℝ, t ∈ Set.Icc 0 1 ∧ (‖u‖:ℂ)*(chi t)^2=u := by
  by_cases hu : u=0
  · refine ⟨0,by constructor <;> norm_num,?_⟩
    simp [hu]
  · have hx : 0<‖u‖ := norm_pos_iff.mpr hu
    have hx0 : (‖u‖:ℂ)≠0 := by exact_mod_cast hx.ne'
    let v := u/(‖u‖:ℂ)
    have hv : ‖v‖=1 := by simp [v,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg u),hx.ne']
    have hvi : 0 ≤ v.im := by
      simp only [v,div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
      exact mul_nonneg him (inv_nonneg.mpr hx.le)
    obtain ⟨t,ht,he⟩ := exists_chi_square hv hvi
    refine ⟨t,ht,?_⟩
    rw [he]
    dsimp [v]
    field_simp [hx0]

end
end Erdos513.ArithmeticPhase
