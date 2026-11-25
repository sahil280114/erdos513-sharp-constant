/-
Derived from Tejasvi Singh Tomar, maximum-term-bound, tag v4,
commit 2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1.
Source: https://github.com/tejasvi/maximum-term-bound
License: Apache-2.0; see vendor/maximum-term-bound/LICENSE.
Modification (24 November 2026): imports use the local Erdos513.Tomar prefix.
The mathematical declarations and proofs are otherwise unchanged at this stage.
-/
/-
Named intermediate hypotheses of the mt51a development (milestones M0-M4 of PLAN.md), stated with
Mathlib definitions only. Each is a `Prop`; the main theorems take the ones not yet proved as
explicit arguments. Indices of vectors in `Fin 5 → ℂ`: position `j` stands for frequency `k = j - 2`.
-/
import Erdos513.Tomar.Statement
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Mt51a

open Filter Metric Complex MeasureTheory Set

/-- The trigonometric polynomial `T_τ(θ) = Σ_{k=-2}^{2} τ_k e^{-ikθ}`. -/
noncomputable def trig (τ : Fin 5 → ℂ) (θ : ℝ) : ℂ :=
  ∑ j : Fin 5, τ j * Complex.exp (-(((j : ℕ) : ℂ) - 2) * (θ : ℂ) * Complex.I)

/-- The normalized `L¹` norm on the circle, `‖g‖₁ = (1/2π) ∫_0^{2π} |g|`. -/
noncomputable def l1 (g : ℝ → ℂ) : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g θ‖

/-- The pairing `⟨c, τ⟩ = Σ_k c_k τ_k`. -/
def pair (c τ : Fin 5 → ℂ) : ℂ := ∑ j : Fin 5, c j * τ j

/-- `e^{iφ}` for real `φ`. -/
noncomputable def cis (φ : ℝ) : ℂ := Complex.exp ((φ : ℂ) * Complex.I)

/-- The coefficient vector `C_0(ξ)` of the equal-gap problem (Section 3.2 of the paper),
`ξ = (σ, x, y, φ_{-2}, φ_{-1}, φ_2)`. -/
noncomputable def C0 (σ x y a b c : ℝ) : Fin 5 → ℂ :=
  ![x * cis a, cis b, 1, (Real.exp (-σ) : ℂ), y * Real.exp (-2 * σ) * cis c]

/-- The coefficient vector `C_1(ξ)`. -/
noncomputable def C1 (σ x y a b c : ℝ) : Fin 5 → ℂ :=
  ![x * Real.exp (-2 * σ) * cis a, Real.exp (-σ) * cis b, 1, 1, y * cis c]

/-- `C_i(ξ)` for `i ∈ {0, 1}`. -/
noncomputable def Cvec (i : Fin 2) (σ x y a b c : ℝ) : Fin 5 → ℂ :=
  if i = 0 then C0 σ x y a b c else C1 σ x y a b c

/-- Theorem 5.3 of the paper in dual form: every `ξ ∈ K` has a certificate `(i, τ)` with
`Re⟨C_i(ξ), τ⟩ > 0` and `‖T_τ‖₁ ≤ β₀ Re⟨C_i(ξ), τ⟩`. -/
def HypK : Prop :=
  ∀ σ x y a b c : ℝ, 0 ≤ σ → x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
    ∃ (i : Fin 2) (τ : Fin 5 → ℂ), 0 < (pair (Cvec i σ x y a b c) τ).re ∧
      l1 (trig τ) ≤ (12601 / 20000 : ℝ) * (pair (Cvec i σ x y a b c) τ).re

/-- `R_p(W, ε) = max_φ (1/p) Σ_{j<p} |W + ε e^{i(φ + 2πj/p)}| - W`. -/
noncomputable def Rp (p : ℕ) (W ε : ℝ) : ℝ :=
  (⨆ φ : ℝ, (p : ℝ)⁻¹ * ∑ j ∈ Finset.range p,
      ‖(W : ℂ) + ε * cis (φ + 2 * Real.pi * j / p)‖) - W

/-- `U_p(τ, ε) = ‖T_τ‖₁ + (1/2π) ∫_0^{2π} R_p(|T_τ(X)|, ε) dX`. -/
noncomputable def Up (p : ℕ) (τ : Fin 5 → ℂ) (ε : ℝ) : ℝ :=
  l1 (trig τ) + (2 * Real.pi)⁻¹ * ∫ X in (0 : ℝ)..2 * Real.pi, Rp p ‖trig τ X‖ ε

/-- The set `Z(s, κ)` of vectors `(z_{-2}, z_{-1}, 1, 1, z_2)` with `|z_{-2}| ≤ e^{-2κs}`,
`|z_{-1}| ≤ e^{-κs}`, `|z_2| ≤ 1`. -/
def Zset (s κ : ℝ) : Set (Fin 5 → ℂ) :=
  {z | z 2 = 1 ∧ z 3 = 1 ∧ ‖z 0‖ ≤ Real.exp (-2 * κ * s) ∧ ‖z 1‖ ≤ Real.exp (-κ * s) ∧ ‖z 4‖ ≤ 1}

/-- Theorem 5.4 of the paper in dual form. -/
def HypJ : Prop :=
  ∀ p : ℕ, 2 ≤ p → ∀ s₁ : ℝ, 0 ≤ s₁ → ∀ z ∈ Zset s₁ ((p : ℝ) / (p - 1)),
    ∃ (τ : Fin 5 → ℂ) (ε : ℝ), 0 ≤ ε ∧ 0 < (pair z τ).re + ε * Real.exp (-s₁) ∧
      Up p τ ε ≤ (12601 / 20000 : ℝ) * ((pair z τ).re + ε * Real.exp (-s₁))

/-- Propositions 3.2 and 3.3 together with the existence of events at arbitrarily large radii
(Section 3 of the paper), in the dual form used by the proof. -/
def HypReduction : Prop :=
  ∀ f : ℂ → ℂ, IsTranscendentalEntire f → ∀ R₀ : ℝ, ∃ r₀ r₁ : ℝ, R₀ ≤ r₀ ∧ r₀ ≤ r₁ ∧
    ((∃ σ x y a b c : ℝ, 0 ≤ σ ∧ x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 ∧
        ∀ (i : Fin 2) (τ : Fin 5 → ℂ),
          maxTerm f (if i = 0 then r₀ else r₁) * (pair (Cvec i σ x y a b c) τ).re ≤
            maxModulus f (if i = 0 then r₀ else r₁) * l1 (trig τ)) ∨
     (∃ (p : ℕ) (s₁ : ℝ) (z : Fin 5 → ℂ) (i : Fin 2), 2 ≤ p ∧ 0 ≤ s₁ ∧
        z ∈ Zset s₁ ((p : ℝ) / (p - 1)) ∧
        ∀ (τ : Fin 5 → ℂ) (ε : ℝ), 0 ≤ ε → 0 < (pair z τ).re + ε * Real.exp (-s₁) →
          maxTerm f (if i = 0 then r₀ else r₁) * ((pair z τ).re + ε * Real.exp (-s₁)) ≤
            maxModulus f (if i = 0 then r₀ else r₁) * Up p τ ε))

/-- `r_∞(u) = (1/2π) ∫_0^{2π} |u + e^{it}| dt - u`. -/
noncomputable def rinf (u : ℝ) : ℝ := l1 (fun t => (u : ℂ) + cis t) - u

/-- `|binom(1/2, P)|`. -/
noncomputable def binomHalfAbs (P : ℕ) : ℝ :=
  |(∏ i ∈ Finset.range P, ((1 : ℝ) / 2 - i)) / P.factorial|

/-- The error term `err(P, u)` of Lemma 4.2(iii). -/
noncomputable def err (P : ℕ) (u : ℝ) : ℝ :=
  if u = 1 then 2 * Real.pi / (3 * P ^ 2)
  else min (2 * Real.pi * min u 1 / (3 * P ^ 2))
    (4 * max u 1 * binomHalfAbs P * (min u u⁻¹) ^ P / (1 - (min u u⁻¹) ^ P))

/-- Lemma 4.2(iii): `r_p(u) ≤ r_∞(u) + err(P, u)` for `p ≥ P ≥ 2` and `u ≥ 0`, where `r_p(u) = R_p(u, 1)`. -/
def HypRp3 : Prop :=
  ∀ P p : ℕ, 2 ≤ P → P ≤ p → ∀ u : ℝ, 0 ≤ u → Rp p u 1 ≤ rinf u + err P u

/-- Milestone M0: the strong form of Theorem 1.1 from the named hypotheses. -/
theorem frequentlyClaim_of (hR : HypReduction) (hK : HypK) (hJ : HypJ) : FrequentlyClaim := by
  intro f hf
  rw [Filter.frequently_atTop]
  intro R₀
  obtain ⟨r₀, r₁, h0, h01, hcase⟩ := hR f hf R₀
  rcases hcase with ⟨σ, x, y, a, b, c, hσ, hx, hy, hw⟩ | ⟨p, s₁, z, i, hp, hs, hz, hw⟩
  · obtain ⟨i, τ, hpos, hle⟩ := hK σ x y a b c hσ hx hy
    refine ⟨if i = 0 then r₀ else r₁, ?_, ?_⟩
    · split_ifs <;> linarith
    · have h1 := hw i τ
      set ρ := if i = 0 then r₀ else r₁
      have hM : 0 ≤ maxModulus f ρ := by
        unfold maxModulus
        apply Real.sSup_nonneg
        rintro _ ⟨z, _, rfl⟩
        exact norm_nonneg _
      have h2 : maxModulus f ρ * l1 (trig τ) ≤
          maxModulus f ρ * ((12601 / 20000 : ℝ) * (pair (Cvec i σ x y a b c) τ).re) :=
        mul_le_mul_of_nonneg_left hle hM
      have h3 : maxTerm f ρ * (pair (Cvec i σ x y a b c) τ).re ≤
          ((12601 / 20000 : ℝ) * maxModulus f ρ) * (pair (Cvec i σ x y a b c) τ).re := by
        nlinarith
      exact le_of_mul_le_mul_right h3 hpos
  · obtain ⟨τ, ε, hε, hpos, hle⟩ := hJ p hp s₁ hs z hz
    refine ⟨if i = 0 then r₀ else r₁, ?_, ?_⟩
    · split_ifs <;> linarith
    · have h1 := hw τ ε hε hpos
      set ρ := if i = 0 then r₀ else r₁
      set L := (pair z τ).re + ε * Real.exp (-s₁)
      have hM : 0 ≤ maxModulus f ρ := by
        unfold maxModulus
        apply Real.sSup_nonneg
        rintro _ ⟨z, _, rfl⟩
        exact norm_nonneg _
      have h2 : maxModulus f ρ * Up p τ ε ≤ maxModulus f ρ * ((12601 / 20000 : ℝ) * L) :=
        mul_le_mul_of_nonneg_left hle hM
      have h3 : maxTerm f ρ * L ≤ ((12601 / 20000 : ℝ) * maxModulus f ρ) * L := by
        nlinarith
      exact le_of_mul_le_mul_right h3 hpos

end Mt51a
