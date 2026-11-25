/-
The actual one-dimensional Taylor cap used in Section12 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.

A lower bound on the second derivative makes F plus a quadratic convex. Its
supporting tangent proves the step gain, including negative derivative steps.
New formalization prepared with AI assistance.
-/
import Erdos513.ScalarComparison
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Erdos513.TaylorCap

open Set

theorem convex_tangent_le {S : Set ℝ} {F : ℝ → ℝ} {x y g : ℝ}
    (hF : ConvexOn ℝ S F) (hx : x ∈ S) (hy : y ∈ S) (hg : HasDerivAt F g x) :
    F x+g*(y-x) ≤ F y := by
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · have h := hF.le_slope_of_hasDerivAt hx hy hxy hg
    rw [slope_def_field] at h
    have hm := (le_div_iff₀ (sub_pos.mpr hxy)).mp h
    linarith
  · simp [hxy]
  · have h := hF.slope_le_of_hasDerivAt hy hx hyx hg
    rw [slope_def_field] at h
    have hm := (div_le_iff₀ (sub_pos.mpr hyx)).mp h
    nlinarith

/-- A genuine second-derivative lower bound gives the quadratic Taylor lower
bound on every convex real domain. No Taylor inequality is assumed. -/
theorem quadratic_lower_bound {S : Set ℝ} {F F' F'' : ℝ → ℝ} {L x y : ℝ}
    (hS : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S)
    (hF : ∀ z ∈ S, HasDerivAt F (F' z) z)
    (hF' : ∀ z ∈ S, HasDerivAt F' (F'' z) z)
    (hcurv : ∀ z ∈ S, -L ≤ F'' z) :
    F x+F' x*(y-x)-(L/2)*(y-x)^2 ≤ F y := by
  let G : ℝ → ℝ := fun z => F z+(L/2)*(z-x)^2
  let G' : ℝ → ℝ := fun z => F' z+L*(z-x)
  let G'' : ℝ → ℝ := fun z => F'' z+L
  have hg (z : ℝ) (hz : z ∈ S) : HasDerivAt G (G' z) z := by
    have h := (hF z hz).add ((((hasDerivAt_id z).sub_const x).pow 2).const_mul (L/2))
    convert h using 1
    · rfl
    · dsimp [G']
      ring
  have hg' (z : ℝ) (hz : z ∈ S) : HasDerivAt G' (G'' z) z := by
    have h := (hF' z hz).add (((hasDerivAt_id z).sub_const x).const_mul L)
    convert h using 1
    · rfl
    · dsimp [G'']
      ring
  have hconv : ConvexOn ℝ S G := by
    apply convexOn_of_hasDerivWithinAt2_nonneg hS
      (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hg z (interior_subset hz)).hasDerivWithinAt)
      (fun z hz => (hg' z (interior_subset hz)).hasDerivWithinAt)
    intro z hz
    dsimp [G'']
    linarith [hcurv z (interior_subset hz)]
  have ht := convex_tangent_le hconv hx hy (hg x hx)
  dsimp [G,G'] at ht
  nlinarith

/-- The step `s*F'(x)` produces the exact gain gamma*F'(x)^2 while it stays
inside the interval on which the cap and curvature bound hold. -/
theorem step_gain_le_cap {F F' F'' : ℝ → ℝ} {C L d s x : ℝ}
    (hd : 0 ≤ d)
    (hF : ∀ z ∈ Icc (x-d) (x+d), HasDerivAt F (F' z) z)
    (hF' : ∀ z ∈ Icc (x-d) (x+d), HasDerivAt F' (F'' z) z)
    (hcurv : ∀ z ∈ Icc (x-d) (x+d), -L ≤ F'' z)
    (hcap : ∀ z ∈ Icc (x-d) (x+d), F z ≤ C)
    (hstep : |s*F' x| ≤ d) :
    F x+ScalarComparison.gamma s L*(F' x)^2 ≤ C := by
  have hx : x ∈ Icc (x-d) (x+d) := ⟨by linarith,by linarith⟩
  obtain ⟨hlo,hhi⟩ := abs_le.mp hstep
  have hy : x+s*F' x ∈ Icc (x-d) (x+d) := ⟨by linarith,by linarith⟩
  have ht := quadratic_lower_bound (convex_Icc (x-d) (x+d)) hx hy hF hF' hcurv
  calc
    F x+ScalarComparison.gamma s L*(F' x)^2 =
        F x+F' x*((x+s*F' x)-x)-(L/2)*((x+s*F' x)-x)^2 := by
      unfold ScalarComparison.gamma
      ring
    _ ≤ F (x+s*F' x) := ht
    _ ≤ C := hcap _ hy

/-- The complete pointwise nonlinear test cap, with the derivative deficit
proved from the actual second-derivative bound and available angular window. -/
theorem nonlinear_test_le_cap {F F' F'' : ℝ → ℝ} {C L d s x K c Dmax : ℝ}
    (hd : 0 ≤ d) (hK : 0 ≤ K) (hc : 0 ≤ c) (hγ : 0 < ScalarComparison.gamma s L)
    (hF : ∀ z ∈ Icc (x-d) (x+d), HasDerivAt F (F' z) z)
    (hF' : ∀ z ∈ Icc (x-d) (x+d), HasDerivAt F' (F'' z) z)
    (hcurv : ∀ z ∈ Icc (x-d) (x+d), -L ≤ F'' z)
    (hcap : ∀ z ∈ Icc (x-d) (x+d), F z ≤ C)
    (hstep : |s*F' x| ≤ d) (hdeficit : C-F x ≤ Dmax)
    (hbudget : K*Dmax+c/ScalarComparison.gamma s L ≤ 1) :
    F x+K*(F x-C)^2+c*(F' x)^2 ≤ C := by
  have hx : x ∈ Icc (x-d) (x+d) := ⟨by linarith,by linarith⟩
  apply ScalarComparison.test_le_cap hK hc hγ (hcap x hx) hdeficit _ hbudget
  linarith [step_gain_le_cap hd hF hF' hcurv hcap hstep]

/-- Version stated directly with Lean's analytic derivatives. Twice continuous
differentiability implies the two differentiability assumptions used here. -/
theorem nonlinear_test_le_cap_deriv {F : ℝ → ℝ} {C L d s x K c Dmax : ℝ}
    (hd : 0 ≤ d) (hK : 0 ≤ K) (hc : 0 ≤ c) (hγ : 0 < ScalarComparison.gamma s L)
    (hF : ∀ z ∈ Icc (x-d) (x+d), DifferentiableAt ℝ F z)
    (hF' : ∀ z ∈ Icc (x-d) (x+d), DifferentiableAt ℝ (deriv F) z)
    (hcurv : ∀ z ∈ Icc (x-d) (x+d), -L ≤ deriv (deriv F) z)
    (hcap : ∀ z ∈ Icc (x-d) (x+d), F z ≤ C)
    (hstep : |s*deriv F x| ≤ d) (hdeficit : C-F x ≤ Dmax)
    (hbudget : K*Dmax+c/ScalarComparison.gamma s L ≤ 1) :
    F x+K*(F x-C)^2+c*(deriv F x)^2 ≤ C :=
  nonlinear_test_le_cap hd hK hc hγ (fun z hz => (hF z hz).hasDerivAt)
    (fun z hz => (hF' z hz).hasDerivAt) hcurv hcap hstep hdeficit hbudget

end Erdos513.TaylorCap
