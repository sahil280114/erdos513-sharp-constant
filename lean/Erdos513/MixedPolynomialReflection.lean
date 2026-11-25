/- Finite-window polynomial reflection for the arbitrary entire-function
reduction. Source: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1,
Section 5. Prepared with AI assistance. -/
import Erdos513.PlateauActualKnots
import Mathlib.Algebra.Polynomial.Reverse

namespace Erdos513.MixedPolynomialReflection

open Complex Polynomial Metric

theorem coeff_eval (p : Polynomial ℂ) (n : ℕ) :
    Mt51a.coeff (fun z => p.eval z) n=p.coeff n := by
  unfold Mt51a.coeff
  rw [Analytic.iteratedDeriv_polynomial]
  change (Polynomial.derivative^[n] p).eval 0/(n.factorial:ℂ)=p.coeff n
  rw [←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative]
  simp only [zero_add,Nat.descFactorial_self,nsmul_eq_mul]
  have hn : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

theorem differentiable_eval (p : Polynomial ℂ) : Differentiable ℂ (fun z => p.eval z) :=
  p.differentiable

theorem inv_pow_sub (r : ℝ) (hr : r≠0) {m j : ℕ} (hj : j ≤ m) :
    (r⁻¹)^(m-j)=(r⁻¹)^m*r^j := by
  rw [inv_pow,inv_pow,pow_sub₀ r hr hj]
  field_simp

theorem reflected_term (p : Polynomial ℂ) (m : ℕ) (hp : p.natDegree ≤ m)
    {r : ℝ} (hr : 0<r) (j : ℕ) :
    Mt51a.term (fun z => (p.reflect m).eval z) r⁻¹ (Polynomial.revAt m j)=
      (r⁻¹)^m*Mt51a.term (fun z => p.eval z) r j := by
  unfold Mt51a.term
  rw [coeff_eval,coeff_reflect,revAt_invol,coeff_eval]
  by_cases hj : j ≤ m
  · rw [revAt_le hj,inv_pow_sub r hr.ne' hj]
    ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (Nat.lt_of_not_ge hj))]
    simp

theorem reflected_isMax (p : Polynomial ℂ) (m : ℕ) (hp : p.natDegree ≤ m)
    {r : ℝ} (hr : 0<r) (n : ℕ) (hn : Mt51a.IsMax (fun z => p.eval z) r n) :
    Mt51a.IsMax (fun z => (p.reflect m).eval z) r⁻¹ (Polynomial.revAt m n) := by
  refine ⟨?_,?_⟩
  · simpa only [coeff_eval,coeff_reflect,revAt_invol] using hn.1
  · intro j
    conv_lhs => rw [←Polynomial.revAt_invol (N:=m) (i:=j)]
    rw [reflected_term p m hp hr,reflected_term p m hp hr]
    exact mul_le_mul_of_nonneg_left (hn.2 _) (by positivity)

theorem reflected_maxTerm (p : Polynomial ℂ) (m : ℕ) (hp : p.natDegree ≤ m)
    {r : ℝ} (hr : 0<r) (n : ℕ) (hn : Mt51a.IsMax (fun z => p.eval z) r n) :
    Mt51a.maxTerm (fun z => (p.reflect m).eval z) r⁻¹=
      (r⁻¹)^m*Mt51a.maxTerm (fun z => p.eval z) r := by
  rw [Mt51a.maxTerm_eq_of_isMax (reflected_isMax p m hp hr n hn),
    reflected_term p m hp hr,Mt51a.maxTerm_eq_of_isMax hn]

theorem eval_reflect (p : Polynomial ℂ) (m : ℕ) (hp : p.natDegree ≤ m)
    {z : ℂ} (hz : z≠0) : (p.reflect m).eval z=p.eval z⁻¹*z^m := by
  letI := invertibleOfNonzero (inv_ne_zero hz)
  have h := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ m p hp
  simp only [invOf_eq_inv,inv_inv,Polynomial.eval₂_id] at h
  have hm : z^m≠0 := pow_ne_zero _ hz
  rw [inv_pow] at h
  field_simp at h
  simpa only [one_div,mul_comm] using h

theorem maxModulus_le_of_sphere {f : ℂ → ℂ} {r B : ℝ} (hr : 0 ≤ r)
    (h : ∀ z : ℂ, ‖z‖=r → ‖f z‖ ≤ B) : Mt51a.maxModulus f r ≤ B := by
  apply csSup_le
  · exact ⟨‖f (r:ℂ)‖,⟨(r:ℂ),by simp [mem_sphere_iff_norm,abs_of_nonneg hr],rfl⟩⟩
  · rintro x ⟨z,hz,rfl⟩
    exact h z (by simpa only [mem_sphere_iff_norm,sub_zero] using hz)

theorem norm_le_maxModulus_of_sphere {f : ℂ → ℂ} (hf : Continuous f)
    {r : ℝ} {z : ℂ} (hz : ‖z‖=r) : ‖f z‖ ≤ Mt51a.maxModulus f r := by
  apply le_csSup
  · exact ((isCompact_sphere (0:ℂ) r).image (continuous_norm.comp hf)).bddAbove
  · exact ⟨z,by simpa only [mem_sphere_iff_norm,sub_zero] using hz,rfl⟩

theorem reflected_maxModulus_le (p : Polynomial ℂ) (m : ℕ)
    (hp : p.natDegree ≤ m) {r : ℝ} (hr : 0<r) :
    Mt51a.maxModulus (fun z => (p.reflect m).eval z) r⁻¹ ≤
      (r⁻¹)^m*Mt51a.maxModulus (fun z => p.eval z) r := by
  apply maxModulus_le_of_sphere (inv_nonneg.mpr hr.le)
  intro z hz
  have hzn : z≠0 := by intro he; rw [he,norm_zero] at hz; exact (inv_pos.mpr hr).ne' hz.symm
  rw [eval_reflect p m hp hzn,norm_mul,norm_pow,hz,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact norm_le_maxModulus_of_sphere p.continuous (by rw [norm_inv,hz,inv_inv])

theorem reflected_cap (p : Polynomial ℂ) (m : ℕ) (hp : p.natDegree ≤ m)
    {r C : ℝ} (hr : 0<r) (n : ℕ) (hn : Mt51a.IsMax (fun z => p.eval z) r n)
    (hcap : Mt51a.maxModulus (fun z => p.eval z) r ≤
      C*Mt51a.maxTerm (fun z => p.eval z) r) :
    Mt51a.maxModulus (fun z => (p.reflect m).eval z) r⁻¹ ≤
      C*Mt51a.maxTerm (fun z => (p.reflect m).eval z) r⁻¹ := by
  rw [reflected_maxTerm p m hp hr n hn]
  have h := (reflected_maxModulus_le p m hp hr).trans
    (mul_le_mul_of_nonneg_left hcap (by positivity : 0 ≤ (r⁻¹)^m))
  convert h using 1 <;> ring

end Erdos513.MixedPolynomialReflection
