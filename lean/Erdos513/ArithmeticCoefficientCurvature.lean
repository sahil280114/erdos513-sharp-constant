/-
Curvature invariance under actual radial Taylor scaling, and the curvature
unit-disk bound at two tied arithmetic Taylor terms. These are exact inputs
to the long exposed-run construction of Section11, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.CurvatureCompactLimit

namespace Erdos513.ArithmeticCoefficientCurvature

open CurvatureCoefficientProducts CurvatureCompactLimit

noncomputable section

theorem quotient_invariant_of_balanced_powers (a b c z : ℂ) (hz : z≠0)
    (i j k : ℕ) (h : i+k=2*j) :
    (a*z^i)*(c*z^k)/(b*z^j)^2=a*c/b^2 := by
  have hp : z^i*z^k=(z^j)^2 := by
    rw [← pow_add,h,pow_mul]
    rw [← pow_mul,← pow_mul]
    congr 1
    omega
  calc
    _ = (a*c)*(z^i*z^k)/(b^2*(z^j)^2) := by rw [mul_pow]; ring
    _ = a*c/b^2 := by rw [hp,mul_div_mul_right _ _ (pow_ne_zero 2 (pow_ne_zero j hz))]

/-- The curvature ratio of three arithmetic Taylor coefficients does not
depend on the positive circle radius used to normalize them. -/
theorem cc_curvature_eq {f : ℂ → ℂ} {r : ℝ} (hr : r≠0) (n d : ℕ) :
    Mt51a.cc f r (n:ℤ)*Mt51a.cc f r ((n+2*d:ℕ):ℤ)/
      (Mt51a.cc f r ((n+d:ℕ):ℤ))^2=
    Mt51a.coeff f n*Mt51a.coeff f (n+2*d)/(Mt51a.coeff f (n+d))^2 := by
  simp only [Mt51a.cc_natCast]
  exact quotient_invariant_of_balanced_powers _ _ _ _ (by exact_mod_cast hr)
    n (n+d) (n+2*d) (by omega)

theorem norm_secondRatio_le_one (a : ℤ → ℂ) (k : ℤ)
    (h1 : a (k+1)≠0) (htie : ‖a k‖=‖a (k+1)‖)
    (h2 : ‖a (k+2)‖≤‖a (k+1)‖) : ‖secondRatio a k‖≤1 := by
  simp only [secondRatio,norm_div,norm_mul,norm_pow]
  apply (div_le_one (sq_pos_of_pos (norm_pos_iff.mpr h1))).2
  rw [htie]
  nlinarith [norm_nonneg (a (k+1))]

theorem arithmeticCoefficients_zero (f : ℂ → ℂ) (r : ℝ) (n d : ℕ) :
    arithmeticCoefficients f r n d 0=Mt51a.cc f r (n:ℤ) := by
  simp [arithmeticCoefficients]

theorem arithmeticCoefficients_one (f : ℂ → ℂ) (r : ℝ) (n d : ℕ) :
    arithmeticCoefficients f r n d 1=Mt51a.cc f r ((n+d:ℕ):ℤ) := by
  simp [arithmeticCoefficients]

theorem arithmeticCoefficients_two (f : ℂ → ℂ) (r : ℝ) (n d : ℕ) :
    arithmeticCoefficients f r n d 2=Mt51a.cc f r ((n+2*d:ℕ):ℤ) := by
  simp only [arithmeticCoefficients,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

/-- Every actual double knot bounds its next arithmetic curvature by one.
The next coefficient need not itself be maximal at the same knot. -/
theorem norm_cc_curvature_le_one {f : ℂ → ℂ} {r : ℝ} (hr : 0<r)
    {n d : ℕ} (h0 : Mt51a.IsMax f r n) (h1 : Mt51a.IsMax f r (n+d)) :
    ‖Mt51a.cc f r (n:ℤ)*Mt51a.cc f r ((n+2*d:ℕ):ℤ)/
      (Mt51a.cc f r ((n+d:ℕ):ℤ))^2‖≤1 := by
  have hne : arithmeticCoefficients f r n d (0+1)≠0 := by
    rw [zero_add,arithmeticCoefficients_one]
    exact Analytic.cc_ne_zero_of_isMax hr h1
  have ht : ‖arithmeticCoefficients f r n d 0‖=
      ‖arithmeticCoefficients f r n d (0+1)‖ := by
    rw [zero_add,arithmeticCoefficients_zero,arithmeticCoefficients_one,
      Analytic.norm_cc_eq_maxTerm_of_isMax hr.le h0,
      Analytic.norm_cc_eq_maxTerm_of_isMax hr.le h1]
  have hb : ‖arithmeticCoefficients f r n d (0+2)‖≤
      ‖arithmeticCoefficients f r n d (0+1)‖ := by
    rw [zero_add,zero_add,arithmeticCoefficients_one,arithmeticCoefficients_two,
      Mt51a.norm_cc_natCast hr.le,Mt51a.norm_cc_natCast hr.le]
    exact h1.2 _
  simpa only [secondRatio,zero_add,arithmeticCoefficients_zero,arithmeticCoefficients_one,
    arithmeticCoefficients_two] using norm_secondRatio_le_one _ 0 hne ht hb

theorem norm_coefficient_curvature_le_one {f : ℂ → ℂ} {r : ℝ} (hr : 0<r)
    {n d : ℕ} (h0 : Mt51a.IsMax f r n) (h1 : Mt51a.IsMax f r (n+d)) :
    ‖Mt51a.coeff f n*Mt51a.coeff f (n+2*d)/(Mt51a.coeff f (n+d))^2‖≤1 := by
  rw [← cc_curvature_eq hr.ne' n d]
  exact norm_cc_curvature_le_one hr h0 h1

theorem arithmeticCoefficients_shift (f : ℂ → ℂ) (r : ℝ) (n m d : ℕ)
    (i : ℤ) (h : (n:ℤ)+(d:ℤ)*i=(m:ℤ)) (j : ℤ) :
    arithmeticCoefficients f r n d (i+j)=arithmeticCoefficients f r m d j := by
  unfold arithmeticCoefficients
  congr 1
  calc
    _ = ((n:ℤ)+(d:ℤ)*i)+(d:ℤ)*j := by ring
    _ = _ := by rw [h]

theorem secondRatio_arithmetic_shift {f : ℂ → ℂ} {r : ℝ} (hr : r≠0)
    (n m d : ℕ) (i : ℤ) (h : (n:ℤ)+(d:ℤ)*i=(m:ℤ)) :
    secondRatio (arithmeticCoefficients f r n d) i=
      Mt51a.coeff f m*Mt51a.coeff f (m+2*d)/(Mt51a.coeff f (m+d))^2 := by
  have h0 := arithmeticCoefficients_shift f r n m d i h 0
  simp only [add_zero] at h0
  rw [secondRatio,h0,arithmeticCoefficients_shift f r n m d i h 2,
    arithmeticCoefficients_shift f r n m d i h 1,
    arithmeticCoefficients_zero,arithmeticCoefficients_one,arithmeticCoefficients_two,
    cc_curvature_eq hr m d]

theorem arithmeticCoefficients_ne_zero {f : ℂ → ℂ} {r : ℝ} (hr : r≠0)
    (n m d : ℕ) (i : ℤ) (h : (n:ℤ)+(d:ℤ)*i=(m:ℤ))
    (hm : Mt51a.coeff f m≠0) : arithmeticCoefficients f r n d i≠0 := by
  have he := arithmeticCoefficients_shift f r n m d i h 0
  simp only [add_zero,arithmeticCoefficients_zero,Mt51a.cc_natCast] at he
  rw [he]
  exact mul_ne_zero hm (pow_ne_zero _ (by exact_mod_cast hr))

end
end Erdos513.ArithmeticCoefficientCurvature
