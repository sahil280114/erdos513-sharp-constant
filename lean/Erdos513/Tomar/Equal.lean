/-
Derived from Tejasvi Singh Tomar, maximum-term-bound, tag v4,
commit 2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1.
Source: https://github.com/tejasvi/maximum-term-bound
License: Apache-2.0; see vendor/maximum-term-bound/LICENSE.
Modification (24 November 2026): imports use the local Erdos513.Tomar prefix.
The mathematical declarations and proofs are otherwise unchanged at this stage.
-/
/-
Proposition 3.2 of the paper (equal gaps): at an event with `d = d'`, the two jump radii give
`μ(r_i) Re⟨C_i(ξ), τ⟩ ≤ M(r_i) ‖T_τ‖₁` for one `ξ ∈ K`, both `i` and every `τ`.
-/
import Erdos513.Tomar.Events
import Erdos513.Tomar.Invariance
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Mt51a

open Complex Filter Metric Set
open scoped Real

variable {f : ℂ → ℂ}

theorem cc_natCast (r : ℝ) (k : ℕ) : cc f r k = coeff f k * (r : ℂ) ^ k := by
  simp [cc]

theorem cc_of_neg (r : ℝ) {k : ℤ} (hk : k < 0) : cc f r k = 0 := by
  simp [cc, not_le.mpr hk]

theorem norm_cc_natCast {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : ‖cc f r k‖ = term f r k := by
  rw [cc_natCast]
  simp [term, norm_mul, norm_pow, Complex.norm_real, abs_of_nonneg hr]

theorem norm_cc_le {r : ℝ} (hr : 0 ≤ r) {m : ℕ} (hm : IsMax f r m) (k : ℤ) :
    ‖cc f r k‖ ≤ term f r m := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [cc_of_neg r hk, norm_zero]
    exact term_nonneg r hr m
  · obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [norm_cc_natCast hr]
    exact hm.2 k'

theorem cc_scale {r₀ r₁ : ℝ} (h0 : r₀ ≠ 0) (k : ℤ) :
    cc f r₁ k = cc f r₀ k * ((r₁ / r₀ : ℝ) : ℂ) ^ k.toNat := by
  rcases lt_or_ge k 0 with hk | hk
  · simp [cc_of_neg _ hk]
  · obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp only [cc_natCast, Int.toNat_natCast]
    have h0' : (r₀ : ℂ) ≠ 0 := by exact_mod_cast h0
    push_cast
    rw [div_pow]
    field_simp

/-- `‖c · g‖₁ = |c| ‖g‖₁`. -/
theorem l1_const_mul (c : ℂ) (g : ℝ → ℂ) : l1 (fun θ => c * g θ) = ‖c‖ * l1 g := by
  unfold l1
  simp only [norm_mul]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The window bound normalized by a coefficient `γ = c_n(r) ≠ 0`: for every `τ`,
`|Σ_j (c_{n + d(j-2)}(r)/γ) e^{-i(j-2)β} τ_j| ≤ M(r) ‖T_τ‖₁ / |γ|`. -/
theorem window_normalized (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r) (n : ℤ) (d : ℕ)
    (hd : 1 ≤ d) (β : ℝ) {γ : ℂ} (hγ : γ ≠ 0) (τ : Fin 5 → ℂ) :
    ‖γ‖ * ‖∑ j : Fin 5, (cc f r (n + d * ((j : ℕ) - 2 : ℤ)) / γ *
        Complex.exp (-(((j : ℕ) : ℂ) - 2) * β * I)) * τ j‖ ≤ maxModulus f r * l1 (trig τ) := by
  have hγn : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  have hw := norm_sum_cc_mul_le hf hr (fun j : Fin 5 => n + d * ((j : ℕ) - 2 : ℤ))
    (fun j => (τ j * Complex.exp (-(((j : ℕ) : ℂ) - 2) * β * I)) / γ)
  have hl1 : l1 (fun θ => ∑ j : Fin 5, (τ j * Complex.exp (-(((j : ℕ) : ℂ) - 2) * β * I)) / γ *
      Complex.exp (-(((n + d * ((j : ℕ) - 2 : ℤ) : ℤ) : ℂ)) * θ * I)) = ‖γ‖⁻¹ * l1 (trig τ) := by
    have h := l1_const_mul γ⁻¹ (fun θ => ∑ j : Fin 5,
      (τ j * Complex.exp (-(((j : ℕ) : ℂ) - 2) * β * I)) *
        Complex.exp (-((n : ℂ) + d * (((j : ℕ) : ℂ) - 2)) * θ * I))
    rw [l1_window τ n d hd β, norm_inv] at h
    rw [← h]
    congr 1
    funext θ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [hl1] at hw
  have hsum : (∑ j : Fin 5, (cc f r (n + d * ((j : ℕ) - 2 : ℤ)) / γ *
        Complex.exp (-(((j : ℕ) : ℂ) - 2) * β * I)) * τ j) =
      ∑ j : Fin 5, cc f r (n + d * ((j : ℕ) - 2 : ℤ)) *
        ((τ j * Complex.exp (-(((j : ℕ) : ℂ) - 2) * β * I)) / γ) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  calc ‖γ‖ * ‖∑ j : Fin 5, cc f r (n + d * ((j : ℕ) - 2 : ℤ)) *
        ((τ j * Complex.exp (-(((j : ℕ) : ℂ) - 2) * β * I)) / γ)‖
      ≤ ‖γ‖ * (maxModulus f r * (‖γ‖⁻¹ * l1 (trig τ))) := mul_le_mul_of_nonneg_left hw hγn.le
    _ = maxModulus f r * l1 (trig τ) := by field_simp

/-- `exp(-(m - 2) β i) = exp(-(m - 2) β i)` written for a natural index. -/
noncomputable def rotW (f : ℂ → ℂ) (r : ℝ) (n : ℤ) (d : ℕ) (γ : ℂ) (β : ℝ) (m : ℕ) : ℂ :=
  cc f r (n + d * ((m : ℤ) - 2)) / γ * Complex.exp (-((m : ℂ) - 2) * β * I)

theorem norm_exp_phase (m : ℕ) (β : ℝ) : ‖Complex.exp (-((m : ℂ) - 2) * β * I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- Proposition 3.2 (equal gaps). -/
theorem equal_case (hf : Differentiable ℂ f) {r₀ r₁ : ℝ} (h0 : 0 < r₀) (h01 : r₀ ≤ r₁)
    {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hA : IsMax f r₀ (n - d)) (hB : IsMax f r₀ n) (hC : IsMax f r₁ n) (hD : IsMax f r₁ (n + d)) :
    ∃ σ x y a b c : ℝ, 0 ≤ σ ∧ x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 ∧
      ∀ (i : Fin 2) (τ : Fin 5 → ℂ),
        maxTerm f (if i = 0 then r₀ else r₁) * (pair (Cvec i σ x y a b c) τ).re ≤
          maxModulus f (if i = 0 then r₀ else r₁) * l1 (trig τ) := by
  have h1 : 0 < r₁ := lt_of_lt_of_le h0 h01
  set ρ : ℝ := r₁ / r₀ with hρ
  have hρ1 : 1 ≤ ρ := (one_le_div h0).mpr h01
  have hρ0 : 0 < ρ := by linarith
  set σ : ℝ := d * Real.log ρ with hσ
  have hσ0 : 0 ≤ σ := mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg hρ1)
  have hexpσ : Real.exp σ = ρ ^ d := by
    rw [hσ, Real.exp_nat_mul, Real.exp_log hρ0]
  set γ₀ : ℂ := cc f r₀ (n : ℤ) with hγ₀
  set γ₁ : ℂ := cc f r₁ (n : ℤ) with hγ₁
  have hγ₀n : ‖γ₀‖ = term f r₀ n := norm_cc_natCast h0.le n
  have hγ₁n : ‖γ₁‖ = term f r₁ n := norm_cc_natCast h1.le n
  have hγ₀ne : γ₀ ≠ 0 := norm_pos_iff.mp (hγ₀n ▸ term_pos h0 hB.1)
  have hγ₁ne : γ₁ ≠ 0 := norm_pos_iff.mp (hγ₁n ▸ term_pos h1 hC.1)
  have hscale : ∀ k : ℤ, cc f r₁ k = cc f r₀ k * (ρ : ℂ) ^ k.toNat := fun k => cc_scale h0.ne' k
  have hγ₁eq : γ₁ = γ₀ * (ρ : ℂ) ^ n := by
    rw [hγ₁, hscale]
    simp [hγ₀]
  set β : ℝ := arg (cc f r₀ ((n : ℤ) + d * ((3 : ℕ) - 2 : ℤ)) / γ₀) with hβ
  set W : ℕ → ℂ := rotW f r₀ n d γ₀ β with hW
  set W' : ℕ → ℂ := rotW f r₁ n d γ₁ β with hW'
  -- the base coefficient `b_1` and its modulus `e^{-σ}`
  set B3 : ℂ := cc f r₀ ((n : ℤ) + d * ((3 : ℕ) - 2 : ℤ)) / γ₀ with hB3
  have hk3 : ((n : ℤ) + d * ((3 : ℕ) - 2 : ℤ)) = ((n + d : ℕ) : ℤ) := by push_cast; ring
  have hB3norm : ‖B3‖ = Real.exp (-σ) := by
    rw [hB3, norm_div, hk3, norm_cc_natCast h0.le, hγ₀n]
    have e1 : term f r₁ (n + d) = term f r₁ n := le_antisymm (hC.2 _) (hD.2 _)
    have s1 : term f r₁ (n + d) = term f r₀ (n + d) * ρ ^ (n + d) := by
      simp only [term, hρ]; rw [div_pow]; field_simp
    have s2 : term f r₁ n = term f r₀ n * ρ ^ n := by
      simp only [term, hρ]; rw [div_pow]; field_simp
    have ht0 : 0 < term f r₀ n := term_pos h0 hB.1
    have hρn : 0 < ρ ^ n := pow_pos hρ0 n
    have hρd : 0 < ρ ^ d := pow_pos hρ0 d
    rw [Real.exp_neg, hexpσ]
    have : term f r₀ (n + d) * ρ ^ (n + d) = term f r₀ n * ρ ^ n := by rw [← s1, ← s2, e1]
    rw [pow_add] at this
    field_simp
    nlinarith
  have hW3 : W 3 = (Real.exp (-σ) : ℂ) := by
    simp only [hW, rotW]
    have hpol := norm_mul_exp_arg_mul_I B3
    rw [← hB3norm]
    calc cc f r₀ ((n : ℤ) + d * ((3 : ℕ) - 2 : ℤ)) / γ₀ * Complex.exp (-(((3 : ℕ) : ℂ) - 2) * β * I)
        = B3 * Complex.exp (-(β * I)) := by rw [hB3]; congr 2; push_cast; ring
      _ = (‖B3‖ : ℂ) * Complex.exp (arg B3 * I) * Complex.exp (-(β * I)) := by rw [hpol]
      _ = (‖B3‖ : ℂ) := by
        rw [hβ, mul_assoc, ← Complex.exp_add]
        simp
  have hW2 : W 2 = 1 := by
    simp only [hW, rotW]
    have : ((n : ℤ) + d * (((2 : ℕ) : ℤ) - 2)) = (n : ℤ) := by push_cast; ring
    rw [this, ← hγ₀, div_self hγ₀ne]
    simp
  have hW1n : ‖W 1‖ = 1 := by
    simp only [hW, rotW, norm_mul, norm_exp_phase, mul_one, norm_div]
    have : ((n : ℤ) + d * (((1 : ℕ) : ℤ) - 2)) = ((n - d : ℕ) : ℤ) := by push_cast [hdn]; ring
    rw [this, norm_cc_natCast h0.le, hγ₀n]
    have e : term f r₀ (n - d) = term f r₀ n := le_antisymm (hB.2 _) (hA.2 _)
    rw [e, div_self (term_pos h0 hB.1).ne']
  have hW0le : ‖W 0‖ ≤ 1 := by
    simp only [hW, rotW, norm_mul, norm_exp_phase, mul_one, norm_div]
    rw [hγ₀n, div_le_one (term_pos h0 hB.1)]
    exact norm_cc_le h0.le hB _
  have hW'4le : ‖W' 4‖ ≤ 1 := by
    simp only [hW', rotW, norm_mul, norm_exp_phase, mul_one, norm_div]
    rw [hγ₁n, div_le_one (term_pos h1 hC.1)]
    exact norm_cc_le h1.le hC _
  -- relation between the two radii
  have hWW' : ∀ m : ℕ, 0 ≤ (n : ℤ) + d * ((m : ℤ) - 2) →
      W' m = W m * (ρ : ℂ) ^ ((((n : ℤ) + d * ((m : ℤ) - 2))).toNat) / (ρ : ℂ) ^ n := by
    intro m _
    simp only [hW', hW, rotW]
    rw [hscale, hγ₁eq]
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    field_simp
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  have hexpσc : ((Real.exp σ : ℝ) : ℂ) = (ρ : ℂ) ^ d := by rw [hexpσ]; push_cast; ring
  have hexpnσc : ((Real.exp (-σ) : ℝ) : ℂ) = ((ρ : ℂ) ^ d)⁻¹ := by
    rw [Real.exp_neg, Complex.ofReal_inv, hexpσc]
  have hexp2c : ((Real.exp (-2 * σ) : ℝ) : ℂ) = (((ρ : ℂ) ^ d) ^ 2)⁻¹ := by
    rw [show -2 * σ = -(((2 : ℕ) : ℝ) * σ) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul,
      Complex.ofReal_inv, Complex.ofReal_pow, hexpσc]
  have hX : ((ρ : ℂ) ^ d) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hρc)
  have hY : (ρ : ℂ) ^ d ≠ 0 := pow_ne_zero _ hρc
  -- W' in terms of W
  have hW'1 : W' 1 = W 1 * ((ρ : ℂ) ^ d)⁻¹ := by
    rw [hWW' 1 (by push_cast; omega)]
    have ht : ((n : ℤ) + d * ((1 : ℕ) - 2 : ℤ)).toNat = n - d := by omega
    rw [ht]
    have hn : (ρ : ℂ) ^ n = (ρ : ℂ) ^ (n - d) * (ρ : ℂ) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hdn]
    rw [hn]
    field_simp
  have hW'2 : W' 2 = 1 := by
    simp only [hW', rotW]
    have : ((n : ℤ) + d * (((2 : ℕ) : ℤ) - 2)) = (n : ℤ) := by push_cast; ring
    rw [this, ← hγ₁, div_self hγ₁ne]
    simp
  have hW'3 : W' 3 = 1 := by
    rw [hWW' 3 (by push_cast; omega)]
    have ht : ((n : ℤ) + d * ((3 : ℕ) - 2 : ℤ)).toNat = n + d := by omega
    rw [ht, hW3, hexpnσc, pow_add]
    field_simp
  have hW'4 : W' 4 = W 4 * ((ρ : ℂ) ^ d) ^ 2 := by
    rw [hWW' 4 (by push_cast; omega)]
    have ht : ((n : ℤ) + d * ((4 : ℕ) - 2 : ℤ)).toNat = n + 2 * d := by omega
    rw [ht, pow_add]
    field_simp
    ring
  have hW'0 : W' 0 = W 0 * (((ρ : ℂ) ^ d) ^ 2)⁻¹ := by
    by_cases h2d : 2 * d ≤ n
    · rw [hWW' 0 (by push_cast; omega)]
      have ht : ((n : ℤ) + d * ((0 : ℕ) - 2 : ℤ)).toNat = n - 2 * d := by omega
      rw [ht]
      have hn : (ρ : ℂ) ^ n = (ρ : ℂ) ^ (n - 2 * d) * ((ρ : ℂ) ^ d) ^ 2 := by
        rw [← pow_mul, ← pow_add, mul_comm d 2, Nat.sub_add_cancel h2d]
      rw [hn]
      field_simp
    · have hneg : (n : ℤ) + d * ((0 : ℕ) - 2 : ℤ) < 0 := by push_cast; omega
      simp only [hW', hW, rotW]
      rw [cc_of_neg _ hneg, cc_of_neg _ hneg]
      simp
  -- the point ξ
  set x : ℝ := ‖W 0‖ with hx
  set a : ℝ := arg (W 0) with ha
  set b : ℝ := arg (W 1) with hb
  set y : ℝ := ‖W' 4‖ with hy
  set c : ℝ := arg (W 4) with hc
  have hpolar : ∀ z : ℂ, (‖z‖ : ℂ) * cis (arg z) = z := fun z => by
    simp only [cis]; exact norm_mul_exp_arg_mul_I z
  have hy' : (y : ℂ) = (‖W 4‖ : ℂ) * ((ρ : ℂ) ^ d) ^ 2 := by
    rw [hy, hW'4, norm_mul, norm_pow, norm_pow]
    push_cast
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
  have hC0 : ∀ j : Fin 5, C0 σ x y a b c j = W j := by
    intro j
    fin_cases j
    · show (x : ℂ) * cis a = W 0
      exact hpolar (W 0)
    · show cis b = W 1
      have := hpolar (W 1)
      rw [hW1n] at this
      simpa using this
    · show (1 : ℂ) = W 2
      exact hW2.symm
    · show ((Real.exp (-σ) : ℝ) : ℂ) = W 3
      exact hW3.symm
    · show (y : ℂ) * ((Real.exp (-2 * σ) : ℝ) : ℂ) * cis c = W 4
      rw [hy', hexp2c]
      calc (‖W 4‖ : ℂ) * ((ρ : ℂ) ^ d) ^ 2 * ((((ρ : ℂ) ^ d) ^ 2)⁻¹) * cis c
          = (‖W 4‖ : ℂ) * cis c := by field_simp
        _ = W 4 := hpolar (W 4)
  have hC1 : ∀ j : Fin 5, C1 σ x y a b c j = W' j := by
    intro j
    fin_cases j
    · show (x : ℂ) * ((Real.exp (-2 * σ) : ℝ) : ℂ) * cis a = W' 0
      rw [hexp2c, hW'0, ← hpolar (W 0)]
      ring
    · show ((Real.exp (-σ) : ℝ) : ℂ) * cis b = W' 1
      have := hpolar (W 1)
      rw [hW1n] at this
      simp only [Complex.ofReal_one, one_mul] at this
      rw [hexpnσc, hW'1, ← this]
      ring
    · show (1 : ℂ) = W' 2
      exact hW'2.symm
    · show (1 : ℂ) = W' 3
      exact hW'3.symm
    · show (y : ℂ) * cis c = W' 4
      rw [hy', hW'4]
      calc (‖W 4‖ : ℂ) * ((ρ : ℂ) ^ d) ^ 2 * cis c = ((‖W 4‖ : ℂ) * cis c) * ((ρ : ℂ) ^ d) ^ 2 := by
            ring
        _ = W 4 * ((ρ : ℂ) ^ d) ^ 2 := by
            rw [show (‖W 4‖ : ℂ) * cis c = W 4 from hpolar (W 4)]
  refine ⟨σ, x, y, a, b, c, hσ0, ⟨norm_nonneg _, hW0le⟩, ⟨norm_nonneg _, hW'4le⟩, ?_⟩
  intro i τ
  fin_cases i
  · show maxTerm f r₀ * (pair (C0 σ x y a b c) τ).re ≤ maxModulus f r₀ * l1 (trig τ)
    have hp : pair (C0 σ x y a b c) τ = ∑ j : Fin 5, W j * τ j := by
      simp only [pair]
      exact Finset.sum_congr rfl (fun j _ => by rw [hC0 j])
    have hwin := window_normalized hf h0 (n : ℤ) d hd β hγ₀ne τ
    rw [maxTerm_eq_of_isMax hB, ← hγ₀n, hp]
    calc ‖γ₀‖ * (∑ j : Fin 5, W j * τ j).re ≤ ‖γ₀‖ * ‖∑ j : Fin 5, W j * τ j‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (norm_nonneg _)
      _ ≤ maxModulus f r₀ * l1 (trig τ) := hwin
  · show maxTerm f r₁ * (pair (C1 σ x y a b c) τ).re ≤ maxModulus f r₁ * l1 (trig τ)
    have hp : pair (C1 σ x y a b c) τ = ∑ j : Fin 5, W' j * τ j := by
      simp only [pair]
      exact Finset.sum_congr rfl (fun j _ => by rw [hC1 j])
    have hwin := window_normalized hf h1 (n : ℤ) d hd β hγ₁ne τ
    rw [maxTerm_eq_of_isMax hC, ← hγ₁n, hp]
    calc ‖γ₁‖ * (∑ j : Fin 5, W' j * τ j).re ≤ ‖γ₁‖ * ‖∑ j : Fin 5, W' j * τ j‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (norm_nonneg _)
      _ ≤ maxModulus f r₁ * l1 (trig τ) := hwin

end Mt51a
