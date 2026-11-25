/-
Arithmetic Fourier projections and phase gauges preserve the actual circle
norm dual cap. The arithmetic step and lower frequency may vary with the
finite window. Used in the Section11 bilateral limit of Hexagon2611.00583v1.
Prepared with AI assistance, using the attributed Tomar Cauchy/invariance lemmas.
-/
import Erdos513.FejerDual

namespace Erdos513.Fejer

open Complex
open scoped Real

noncomputable section

theorem continuous_test {N : ℕ} (k : Fin N → ℤ) (τ : Fin N → ℂ) :
    Continuous (test k τ) := by
  unfold test
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (continuous_character _)

theorem periodic_test {N : ℕ} (k : Fin N → ℤ) (τ : Fin N → ℂ) :
    Function.Periodic (test k τ) (2*π) := by
  intro θ
  simp only [test,periodic_character _ θ]

theorem affine_test_identity {N : ℕ} (k : Fin N → ℤ) (τ : Fin N → ℂ)
    (n : ℤ) (d : ℕ) (β θ : ℝ) :
    test (fun j => n+(d:ℤ)*k j) (fun j => τ j*character (k j) β) θ=
      character (-n) θ*test k τ ((d:ℝ)*θ-β) := by
  simp only [test,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : character (k j) β*character (-(n+(d:ℤ)*k j)) θ=
      character (-n) θ*character (-(k j)) ((d:ℝ)*θ-β) := by
    simp only [character,← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = τ j*(character (k j) β*character (-(n+(d:ℤ)*k j)) θ) := by ring
    _ = τ j*(character (-n) θ*character (-(k j)) ((d:ℝ)*θ-β)) := by rw [he]
    _ = _ := by ring

theorem l1_affine_test {N : ℕ} (k : Fin N → ℤ) (τ : Fin N → ℂ)
    (n : ℤ) (d : ℕ) (hd : 0<d) (β : ℝ) :
    Mt51a.l1 (test (fun j => n+(d:ℤ)*k j) (fun j => τ j*character (k j) β))=
      Mt51a.l1 (test k τ) := by
  have hfun := funext (affine_test_identity k τ n d β)
  rw [hfun,Mt51a.l1_mul_unimodular _ _ (norm_character (-n))]
  have hdR : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  have he (θ : ℝ) : (d:ℝ)*θ-β=(d:ℝ)*(θ-β/d) := by field_simp
  simp_rw [he]
  have hp : Function.Periodic (fun θ => test k τ ((d:ℝ)*θ)) (2*π) := by
    intro θ
    change test k τ ((d:ℝ)*(θ+2*π))=test k τ ((d:ℝ)*θ)
    have he' : (d:ℝ)*(θ+2*π)=(d:ℝ)*θ+(d:ℤ)•(2*π) := by simp; ring
    rw [he',(periodic_test k τ).zsmul (d:ℤ)]
  rw [Mt51a.l1_comp_sub hp, Mt51a.l1_comp_mul (periodic_test k τ) (continuous_test k τ) d hd]

/-- The arithmetic projection and gauge preserve every finite dual test,
including frequencies whose original Taylor indices are negative. -/
theorem DualCap.arithmetic_gauge {a : ℤ → ℂ} {C : ℝ} (h : DualCap a C)
    (n : ℤ) (d : ℕ) (hd : 0<d) (β : ℝ) :
    DualCap (fun k => a (n+(d:ℤ)*k)*character k β) C := by
  intro N k τ
  have hh := h N (fun j => n+(d:ℤ)*k j) (fun j => τ j*character (k j) β)
  rw [l1_affine_test k τ n d hd β] at hh
  convert hh using 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Genuine normalized entire-function coefficients satisfy the dual cap. -/
theorem normalizedCoefficient_dualCap {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0<r) {γ : ℂ} (hγ : γ≠0) {C : ℝ}
    (hcap : Mt51a.maxModulus f r≤C*‖γ‖) :
    DualCap (Analytic.normalizedCoefficient f r γ) C := by
  intro N k τ
  unfold test
  simpa only [test,character,Int.cast_neg] using
    Analytic.normalized_window_bound hf hr hγ hcap k τ

/-- Direct production interface for the selected arithmetic progression at
one finite entire-function knot. -/
theorem projected_coefficient_dualCap {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0<r) {γ : ℂ} (hγ : γ≠0) {C : ℝ}
    (hcap : Mt51a.maxModulus f r≤C*‖γ‖)
    (n : ℤ) (d : ℕ) (hd : 0<d) (β : ℝ) :
    DualCap (fun k => Analytic.normalizedCoefficient f r γ (n+(d:ℤ)*k)*character k β) C :=
  (normalizedCoefficient_dualCap hf hr hγ hcap).arithmetic_gauge n d hd β

end
end Erdos513.Fejer
