/-
Uniqueness of critical theta curvature parameters from the proved local
periodic rigidity. This replaces the separate cross-Hessian uniqueness step
once the angular-maximum and angular-root certificates are supplied.
Based on Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1;
this consequence of their periodic comparison was prepared with AI assistance.
-/
import Erdos513.PeriodicComparison

namespace Erdos513.ThetaCriticalUniqueness

open CurvatureMeanTest

def AngularMaximumAtOne (q t : ℝ) : Prop :=
  ∀ Y ∈ Set.Icc (0:ℝ) 1, Theta.squaredValue q t Y ≤ Theta.squaredValue q t 1

theorem activeNorm_sq (q t : ℝ) : (Theta.activeNorm q t)^2=Theta.squaredValue q t 1 := by
  apply Real.sq_sqrt
  unfold Theta.squaredValue
  exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)

theorem base_profile_cap {q t : ℝ} (h : AngularMaximumAtOne q t) (x : ℝ) :
    ‖baseProfile ((q:ℂ)*Theta.arc t) x‖ ≤ Theta.activeNorm q t := by
  have hs := h (Real.cos x^2) (Theta.cos_sq_mem x)
  rw [← ActiveAngles.normSq_baseProfile,← activeNorm_sq,Complex.normSq_eq_norm_sq] at hs
  have ha : 0 ≤ Theta.activeNorm q t := Real.sqrt_nonneg _
  nlinarith [norm_nonneg (baseProfile ((q:ℂ)*Theta.arc t) x)]

theorem curvature_box_diameter {q t q' t' : ℝ}
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (hq' : q' ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht' : t' ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ)) :
    ‖(q':ℂ)*Theta.arc t'-(q:ℂ)*Theta.arc t‖ ≤ ScalarComparison.epsilon := by
  have h := dist_triangle ((q':ℂ)*Theta.arc t') LocalizationGeometry.center ((q:ℂ)*Theta.arc t)
  simp only [dist_eq_norm,norm_sub_rev LocalizationGeometry.center] at h
  have h₀ := LocalizationGeometry.norm_curvature_sub_center_lt hq ht
  have h₁ := LocalizationGeometry.norm_curvature_sub_center_lt hq' ht'
  unfold ScalarComparison.epsilon
  linarith

/-- If the angular maximum certificate holds at both critical candidates,
the complete periodic comparison forces equality of their curvature parameters.
No implicit-function or second-parameter Hessian hypothesis is required. -/
theorem critical_parameters_unique {q t y q' t' y' : ℝ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hbox' : Target.parameterBox q' t' y') (hcritical' : Target.criticalEquations q' t' y')
    (hangular : AngularMaximumAtOne q t) (hangular' : AngularMaximumAtOne q' t') :
    q=q' ∧ t=t' := by
  have hq : 0 < q := by linarith [hbox.1.1]
  have hq' : 0 < q' := by linarith [hbox'.1.1]
  apply Theta.curvature_parameters_injective hq hq'
  by_cases hnorm : Theta.activeNorm q' t' ≤ Theta.activeNorm q t
  · exact (PeriodicComparison.constant_curvature_rigidity hbox hcritical
      (curvature_box_diameter hbox.1 hbox.2.1 hbox'.1 hbox'.2.1)
      (fun x => (base_profile_cap hangular' x).trans hnorm)).symm
  · exact PeriodicComparison.constant_curvature_rigidity hbox' hcritical'
      (curvature_box_diameter hbox'.1 hbox'.2.1 hbox.1 hbox.2.1)
      (fun x => (base_profile_cap hangular x).trans (le_of_not_ge hnorm))

/-- The remaining angular-root uniqueness premise is exactly the one supplied
by strict concavity of the single interior angular interval. -/
theorem critical_triples_unique {q t y q' t' y' : ℝ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hbox' : Target.parameterBox q' t' y') (hcritical' : Target.criticalEquations q' t' y')
    (hangular : AngularMaximumAtOne q t) (hangular' : AngularMaximumAtOne q' t')
    (hroot : Set.InjOn (deriv (Theta.squaredValue q t)) (Set.Icc (633/1000:ℝ) (643/1000:ℝ))) :
    q=q' ∧ t=t' ∧ y=y' := by
  obtain ⟨hq,ht⟩ := critical_parameters_unique hbox hcritical hbox' hcritical' hangular hangular'
  subst q'
  subst t'
  refine ⟨rfl,rfl,?_⟩
  exact hroot hbox.2.2 hbox'.2.2 (hcritical.1.trans hcritical'.1.symm)

end Erdos513.ThetaCriticalUniqueness
