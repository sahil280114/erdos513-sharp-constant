/-
Derived from Tejasvi Singh Tomar, maximum-term-bound, tag v4,
commit 2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1.
Source: https://github.com/tejasvi/maximum-term-bound
License: Apache-2.0; see vendor/maximum-term-bound/LICENSE.
Modification (24 November 2026): imports use the local Erdos513.Tomar prefix.
The mathematical declarations and proofs are otherwise unchanged at this stage.
-/
/-
Invariance of the normalized `L¹` norm on the circle under translation, integer dilation and
unimodular factors (the substitutions behind Lemma 2.4(b), (c), (f) of the paper).
-/
import Erdos513.Tomar.Dual

namespace Mt51a

open Complex MeasureTheory intervalIntegral Function
open scoped Real

theorem norm_exp_mul_I (x : ℝ) : ‖Complex.exp ((x : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem norm_exp_int (n : ℂ) (hn : n.im = 0) (θ : ℝ) : ‖Complex.exp (n * θ * I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [hn]

theorem continuous_l1_integrand {T : ℝ → ℂ} (hc : Continuous T) : Continuous (fun θ => ‖T θ‖) :=
  hc.norm

/-- Translation invariance of `‖·‖₁` for `2π`-periodic functions. -/
theorem l1_comp_sub {T : ℝ → ℂ} (hT : Periodic T (2 * π)) (α : ℝ) :
    l1 (fun θ => T (θ - α)) = l1 T := by
  unfold l1
  congr 1
  have hp : Periodic (fun θ => ‖T θ‖) (2 * π) := fun θ => by simp only [hT θ]
  rw [intervalIntegral.integral_comp_sub_right (fun θ => ‖T θ‖) α]
  have h := hp.intervalIntegral_add_eq (-α) 0
  rw [zero_add] at h
  rw [show (0 : ℝ) - α = -α by ring, show 2 * π - α = -α + 2 * π by ring, h]

/-- Dilation invariance of `‖·‖₁` for continuous `2π`-periodic functions and integers `d ≥ 1`. -/
theorem l1_comp_mul {T : ℝ → ℂ} (hT : Periodic T (2 * π)) (hc : Continuous T) (d : ℕ)
    (hd : 1 ≤ d) : l1 (fun θ => T (d * θ)) = l1 T := by
  unfold l1
  congr 1
  have hp : Periodic (fun θ => ‖T θ‖) (2 * π) := fun θ => by simp only [hT θ]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [intervalIntegral.integral_comp_mul_left (fun θ => ‖T θ‖) hd0, mul_zero]
  have h := hp.intervalIntegral_add_zsmul_eq (d : ℤ) 0
    (fun a b => (hc.norm).intervalIntegrable a b)
  rw [zero_add, zero_add] at h
  have hdm : (d : ℝ) * (2 * π) = (d : ℤ) • (2 * π) := by simp
  rw [hdm, h, smul_eq_mul, zsmul_eq_mul]
  push_cast
  field_simp

/-- A unimodular factor does not change `‖·‖₁`. -/
theorem l1_mul_unimodular (u T : ℝ → ℂ) (hu : ∀ θ, ‖u θ‖ = 1) :
    l1 (fun θ => u θ * T θ) = l1 T := by
  unfold l1
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [norm_mul, hu θ, one_mul]

/-- `T_τ` is `2π`-periodic. -/
theorem trig_periodic (τ : Fin 5 → ℂ) : Periodic (trig τ) (2 * π) := by
  intro θ
  unfold trig
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have h : -(((j : ℕ) : ℂ) - 2) * ((θ + 2 * π : ℝ) : ℂ) * I =
      -(((j : ℕ) : ℂ) - 2) * (θ : ℂ) * I + ((-((j : ℕ) : ℤ) + 2 : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem continuous_trig (τ : Fin 5 → ℂ) : Continuous (trig τ) := by
  unfold trig
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))

/-- The window identity: for integers `n`, `d ≥ 1` and a phase `β`,
`‖Σ_l τ_l e^{-ilβ} e^{-i(n + dl)θ}‖₁ = ‖T_τ‖₁` (indices `l = j - 2`). -/
theorem l1_window (τ : Fin 5 → ℂ) (n : ℤ) (d : ℕ) (hd : 1 ≤ d) (β : ℝ) :
    l1 (fun θ => ∑ j : Fin 5, (τ j * Complex.exp (-(((j : ℕ) : ℂ) - 2) * β * I)) *
      Complex.exp (-((n : ℂ) + d * (((j : ℕ) : ℂ) - 2)) * θ * I)) = l1 (trig τ) := by
  have hpt : ∀ θ : ℝ, (∑ j : Fin 5, (τ j * Complex.exp (-(((j : ℕ) : ℂ) - 2) * β * I)) *
      Complex.exp (-((n : ℂ) + d * (((j : ℕ) : ℂ) - 2)) * θ * I)) =
      Complex.exp (-(n : ℂ) * θ * I) * trig τ (d * (θ + β / d)) := by
    intro θ
    unfold trig
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have e1 : -(((j : ℕ) : ℂ) - 2) * β * I + -((n : ℂ) + d * (((j : ℕ) : ℂ) - 2)) * θ * I =
        -(n : ℂ) * θ * I + -(((j : ℕ) : ℂ) - 2) * (((d * (θ + β / d) : ℝ)) : ℂ) * I := by
      push_cast
      field_simp
      ring
    rw [mul_assoc, ← Complex.exp_add, e1, Complex.exp_add]
    ring
  simp_rw [hpt]
  rw [l1_mul_unimodular _ _ (fun θ => norm_exp_int _ (by simp) θ)]
  have hper : Periodic (fun θ => trig τ (d * θ)) (2 * π) := by
    intro θ
    simp only
    have : (d : ℝ) * (θ + 2 * π) = d * θ + (d : ℤ) • (2 * π) := by simp; ring
    rw [this, (trig_periodic τ).zsmul (d : ℤ)]
  have h1 := l1_comp_sub hper (-(β / d))
  simp only [sub_neg_eq_add] at h1
  rw [h1, l1_comp_mul (trig_periodic τ) (continuous_trig τ) d hd]

end Mt51a
