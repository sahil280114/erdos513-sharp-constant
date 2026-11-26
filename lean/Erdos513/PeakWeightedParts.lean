/- Two integrations by parts against a unimodular exponential, and the
reduction of a symmetric period integral to the inner arc `|φ|≤2t₀`.
These are the analytic tools for the Gram entries of Section 9.1.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 9.1.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.PeakWeightedRegions

namespace Erdos513.PeakWeighted
open Complex MeasureTheory
open scoped Real
noncomputable section

theorem hasDerivAt_exp_div {c : ℂ} (hc : c≠0) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (c*y)/c) (Complex.exp (c*x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => c*(y:ℂ)) c x := by
    simpa only [mul_one,id_eq] using ((hasDerivAt_id (x:ℂ)).const_mul c).comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => Complex.exp (c*y)) (Complex.exp (c*x)*c) x := h1.cexp
  have h3 := h2.div_const c
  rwa [mul_div_cancel_right₀ _ hc] at h3

theorem norm_exp_real_mul_I_mul (κ x : ℝ) : ‖Complex.exp ((κ:ℂ)*I*(x:ℂ))‖=1 := by
  rw [show (κ:ℂ)*I*(x:ℂ)=((κ*x:ℝ):ℂ)*I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Two integrations by parts: a concave-down profile vanishing at both ends
has Fourier-type integrals of size `O(κ⁻²)` with an explicit constant. -/
theorem norm_integral_mul_exp_le {a b : ℝ} (hab : a≤b) {u u' u'' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Set.Icc a b, HasDerivAt u' (u'' x) x)
    (hcont : ContinuousOn u'' (Set.Icc a b)) (hneg : ∀ x ∈ Set.Icc a b, u'' x≤0)
    (hua : u a=0) (hub : u b=0) {κ : ℝ} (hκ : κ≠0) :
    ‖∫ x in a..b, (u x:ℂ)*Complex.exp ((κ:ℂ)*I*(x:ℂ))‖≤
      (|u' a|+|u' b|+(u' a-u' b))/κ^2 := by
  set c : ℂ := (κ:ℂ)*I with hc
  have hc0 : c≠0 := mul_ne_zero (by exact_mod_cast hκ) I_ne_zero
  have hIcc : Set.uIcc a b=Set.Icc a b := Set.uIcc_of_le hab
  have hcont' : ContinuousOn u'' (Set.uIcc a b) := by
    rw [hIcc]
    exact hcont
  have hU : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => (u y:ℂ)) (u' x:ℂ) x := by
    intro x hx
    rw [hIcc] at hx
    exact (hu x hx).ofReal_comp
  have hU' : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => (u' y:ℂ)) (u'' x:ℂ) x := by
    intro x hx
    rw [hIcc] at hx
    exact (hu' x hx).ofReal_comp
  have hE : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => Complex.exp (c*y)/c) (Complex.exp (c*x)) x :=
    fun x _ => hasDerivAt_exp_div hc0 x
  have hu'c : ContinuousOn u' (Set.uIcc a b) := by
    rw [hIcc]
    exact fun x hx => (hu' x hx).continuousAt.continuousWithinAt
  have hcexp : Continuous (fun x : ℝ => Complex.exp (c*x)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hi1 : IntervalIntegrable (fun x : ℝ => (u' x:ℂ)) volume a b :=
    (Complex.continuous_ofReal.comp_continuousOn hu'c).intervalIntegrable
  have hi2 : IntervalIntegrable (fun x : ℝ => (u'' x:ℂ)) volume a b :=
    (Complex.continuous_ofReal.comp_continuousOn hcont').intervalIntegrable
  have hi3 : IntervalIntegrable (fun x : ℝ => Complex.exp (c*x)) volume a b :=
    hcexp.intervalIntegrable _ _
  have hnorm : ∀ x : ℝ, ‖Complex.exp (c*x)‖=1 := fun x => norm_exp_real_mul_I_mul κ x
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hE hi1 hi3
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU' hE hi2 hi3
  have e1 : (∫ x in a..b, (u' x:ℂ)*(Complex.exp (c*x)/c))=
      (∫ x in a..b, (u' x:ℂ)*Complex.exp (c*x))/c := by
    rw [←intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  have e2 : (∫ x in a..b, (u'' x:ℂ)*(Complex.exp (c*x)/c))=
      (∫ x in a..b, (u'' x:ℂ)*Complex.exp (c*x))/c := by
    rw [←intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [e1,hua,hub,Complex.ofReal_zero,zero_mul,zero_mul,sub_zero,zero_sub] at h1
  rw [e2] at h2
  have hI3 : ‖∫ x in a..b, (u'' x:ℂ)*Complex.exp (c*x)‖≤u' a-u' b := by
    calc ‖∫ x in a..b, (u'' x:ℂ)*Complex.exp (c*x)‖
        ≤∫ x in a..b, ‖(u'' x:ℂ)*Complex.exp (c*x)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ x in a..b, -u'' x := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [hIcc] at hx
          simp only [norm_mul,hnorm,mul_one,Complex.norm_real,Real.norm_eq_abs,
            abs_of_nonpos (hneg x hx)]
      _ = -(u' b-u' a) := by
          rw [intervalIntegral.integral_neg,intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x hx => hu' x (hIcc ▸ hx)) hcont'.intervalIntegrable]
      _ = u' a-u' b := by ring
  have key : (∫ x in a..b, (u x:ℂ)*Complex.exp (c*x))=
      -(((u' b:ℂ)*Complex.exp (c*b)-(u' a:ℂ)*Complex.exp (c*a)-
        ∫ x in a..b, (u'' x:ℂ)*Complex.exp (c*x))/c^2) := by
    rw [h1,h2]
    field_simp
  have hcn : ‖c‖^2=κ^2 := by
    rw [hc,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,sq_abs]
  rw [key,norm_neg,norm_div,norm_pow,hcn]
  apply div_le_div_of_nonneg_right _ (sq_nonneg κ)
  calc ‖(u' b:ℂ)*Complex.exp (c*b)-(u' a:ℂ)*Complex.exp (c*a)-
        ∫ x in a..b, (u'' x:ℂ)*Complex.exp (c*x)‖
      ≤‖(u' b:ℂ)*Complex.exp (c*b)-(u' a:ℂ)*Complex.exp (c*a)‖+
        ‖∫ x in a..b, (u'' x:ℂ)*Complex.exp (c*x)‖ := norm_sub_le _ _
    _ ≤ (‖(u' b:ℂ)*Complex.exp (c*b)‖+‖(u' a:ℂ)*Complex.exp (c*a)‖)+(u' a-u' b) :=
        add_le_add (norm_sub_le _ _) hI3
    _ = |u' a|+|u' b|+(u' a-u' b) := by
        rw [norm_mul,norm_mul,hnorm,hnorm,mul_one,mul_one,Complex.norm_real,Complex.norm_real,
          Real.norm_eq_abs,Real.norm_eq_abs]
        ring

/-- A continuous function vanishing on the outer arcs integrates over the inner arc only. -/
theorem integral_eq_inner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E}
    (hF : Continuous F) (hout : ∀ φ, 2*t0≤|φ| → |φ|≤π → F φ=0) :
    (∫ φ in (-π)..π, F φ)=∫ φ in (-(2*t0))..(2*t0), F φ := by
  have ht0 := t0_pos
  have ht1 := t0_lt
  have hI (a b : ℝ) : IntervalIntegrable F volume a b := hF.intervalIntegrable a b
  have hleft : (∫ φ in (-π)..(-(2*t0)), F φ)=0 := by
    have h : (∫ φ in (-π)..(-(2*t0)), F φ)=∫ _φ in (-π)..(-(2*t0)), (0:E) := by
      apply intervalIntegral.integral_congr
      intro φ hφ
      rw [Set.uIcc_of_le (by linarith)] at hφ
      have habs : |φ|=-φ := abs_of_nonpos (by linarith [hφ.2])
      exact hout φ (by rw [habs]; linarith [hφ.2]) (by rw [habs]; linarith [hφ.1])
    rw [h,intervalIntegral.integral_zero]
  have hright : (∫ φ in (2*t0)..π, F φ)=0 := by
    have h : (∫ φ in (2*t0)..π, F φ)=∫ _φ in (2*t0)..π, (0:E) := by
      apply intervalIntegral.integral_congr
      intro φ hφ
      rw [Set.uIcc_of_le (by linarith)] at hφ
      have habs : |φ|=φ := abs_of_nonneg (by linarith [hφ.1])
      exact hout φ (by rw [habs]; exact hφ.1) (by rw [habs]; exact hφ.2)
    rw [h,intervalIntegral.integral_zero]
  rw [←intervalIntegral.integral_add_adjacent_intervals (hI (-π) (-(2*t0))) (hI (-(2*t0)) π),
    ←intervalIntegral.integral_add_adjacent_intervals (hI (-(2*t0)) (2*t0)) (hI (2*t0) π),
    hleft,hright,zero_add,add_zero]

end
end Erdos513.PeakWeighted
