/-
The actual theta angular shape and its consequence for critical-parameter
uniqueness in Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
The seven derivative signs are the kernel-checked certificate statements
instantiated with the true infinite theta jets.
New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.ThetaAngularShape
import Erdos513.Certificates.ThetaAngularInfinite
import Erdos513.ThetaCriticalUniqueness

namespace Erdos513.ThetaAngularShape

open Set

/-- The genuine theta squared modulus satisfies the complete source sign
pattern throughout the actual curvature-parameter box. -/
theorem actual_signPattern (q t : ℝ)
    (hq : q ∈ Icc (28010/100000:ℝ) (28040/100000))
    (ht : t ∈ Icc (43450/100000:ℝ) (43472/100000)) :
    SignPattern (Theta.squaredValue q t) := by
  have hq0 : 0 < q := by linarith [hq.1]
  have hq1 : q < 1 := by linarith [hq.2]
  exact {
    continuous := fun y _ =>
      (Theta.differentiableAt_squaredValue_y q t y hq0 hq1).continuousAt.continuousWithinAt
    derivativeContinuous := fun y _ =>
      (ThetaAngularJets.squaredValue_deriv_hasDerivAt q t y hq0 hq1).continuousAt.continuousWithinAt
    first_positive_left := fun y hy => Certificates.ThetaAngular.first_positive_left q t y hq ht hy
    second_negative_central := fun y hy => Certificates.ThetaAngular.second_negative_central q t y hq ht hy
    first_negative_middle := fun y hy => Certificates.ThetaAngular.first_negative_middle q t y hq ht hy
    second_positive_right := fun y hy => Certificates.ThetaAngular.second_positive_right q t y hq ht hy
    first_positive_right := fun y hy => Certificates.ThetaAngular.first_positive_right q t y hq ht hy
    first_positive_at_left := Certificates.ThetaAngular.first_positive_at_left q t hq ht
    first_negative_at_right := Certificates.ThetaAngular.first_negative_at_right q t hq ht
  }

theorem actual_derivative_injective_bracket (q t : ℝ)
    (hq : q ∈ Icc (28010/100000:ℝ) (28040/100000))
    (ht : t ∈ Icc (43450/100000:ℝ) (43472/100000)) :
    Set.InjOn (deriv (Theta.squaredValue q t)) (Icc (633/1000:ℝ) (643/1000)) :=
  (actual_signPattern q t hq ht).derivative_injective_bracket

theorem actual_existsUnique_peak_root (q t : ℝ)
    (hq : q ∈ Icc (28010/100000:ℝ) (28040/100000))
    (ht : t ∈ Icc (43450/100000:ℝ) (43472/100000)) :
    ∃! Y : ℝ, Y ∈ Ioo (633/1000:ℝ) (643/1000) ∧ deriv (Theta.squaredValue q t) Y = 0 :=
  (actual_signPattern q t hq ht).existsUnique_root

/-- The certified actual function has precisely one peak and one valley,
with the source locations, and no other stationary points on the unit interval. -/
theorem actual_complete_shape (q t : ℝ)
    (hq : q ∈ Icc (28010/100000:ℝ) (28040/100000))
    (ht : t ∈ Icc (43450/100000:ℝ) (43472/100000)) :
    ∃ Y M : ℝ, Y ∈ Ioo (633/1000:ℝ) (643/1000) ∧
      M ∈ Ioo (86/100:ℝ) (90/100) ∧ deriv (Theta.squaredValue q t) Y = 0 ∧
      deriv (Theta.squaredValue q t) M = 0 ∧
      StrictMonoOn (Theta.squaredValue q t) (Icc (0:ℝ) Y) ∧
      StrictAntiOn (Theta.squaredValue q t) (Icc Y M) ∧
      StrictMonoOn (Theta.squaredValue q t) (Icc M 1) ∧
      (∀ x ∈ Icc (0:ℝ) 1, deriv (Theta.squaredValue q t) x = 0 ↔ x=Y ∨ x=M) ∧
      (∀ x ∈ Icc (0:ℝ) 1, Theta.squaredValue q t x ≤
        max (Theta.squaredValue q t 1) (Theta.squaredValue q t Y)) :=
  (actual_signPattern q t hq ht).complete_shape

/-- The angular maximum premise used in periodic rigidity is now discharged
by the actual derivative certificates and the actual critical equations. -/
theorem actual_angularMaximumAtOne {q t y : ℝ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y) :
    ThetaCriticalUniqueness.AngularMaximumAtOne q t :=
  (actual_signPattern q t hbox.1 hbox.2.1).le_endpoint_of_root_equal
    hbox.2.2 hcritical.1 hcritical.2.1

/-- Complete uniqueness of the critical triple inside the stated parameter
box. No residual angular-maximum or derivative-injectivity premise remains.
Existence of such a triple is a separate assertion. -/
theorem actual_critical_triples_unique {q t y q' t' y' : ℝ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hbox' : Target.parameterBox q' t' y') (hcritical' : Target.criticalEquations q' t' y') :
    q=q' ∧ t=t' ∧ y=y' :=
  ThetaCriticalUniqueness.critical_triples_unique hbox hcritical hbox' hcritical'
    (actual_angularMaximumAtOne hbox hcritical) (actual_angularMaximumAtOne hbox' hcritical')
    (actual_derivative_injective_bracket q t hbox.1 hbox.2.1)

end Erdos513.ThetaAngularShape
