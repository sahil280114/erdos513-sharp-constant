/-
Derived from Tejasvi Singh Tomar, maximum-term-bound, tag v4,
commit 2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1.
Source: https://github.com/tejasvi/maximum-term-bound
License: Apache-2.0; see vendor/maximum-term-bound/LICENSE.
Modification (24 November 2026): imports use the local Erdos513.Tomar prefix.
The mathematical declarations and proofs are otherwise unchanged at this stage.
-/
/-
Statement of the maximum-term bound for transcendental entire functions (Erdős problem #513,
constant 51a of the optimization-constants repository): for every transcendental entire `f`,
`liminf_{r → ∞} μ(r)/M(r) ≤ 0.63005`. Mathlib-only definitions.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace Mt51a

open Filter Metric

/-- The `k`-th Taylor coefficient of `f` at `0`, `a_k = f^(k)(0) / k!`. -/
noncomputable def coeff (f : ℂ → ℂ) (k : ℕ) : ℂ := iteratedDeriv k f 0 / (k.factorial : ℂ)

/-- The maximum modulus `M(r) = max_{|z| = r} |f z|`. -/
noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) r)

/-- The maximum term `μ(r) = max_k |a_k| r^k`. -/
noncomputable def maxTerm (f : ℂ → ℂ) (r : ℝ) : ℝ := ⨆ k : ℕ, ‖coeff f k‖ * r ^ k

/-- `f` is a transcendental entire function: entire and not a polynomial. -/
def IsTranscendentalEntire (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ p : Polynomial ℂ, ∃ z, f z ≠ p.eval z

/-- Erdős's constant `B = sup_f liminf_{r → ∞} μ(r)/M(r)` over transcendental entire `f`. -/
noncomputable def B : ℝ :=
  ⨆ f : {f : ℂ → ℂ // IsTranscendentalEntire f},
    liminf (fun r => maxTerm f.1 r / maxModulus f.1 r) atTop

/-- The bound `β₀ = 0.63005`. -/
def beta0 : ℚ := 12601 / 20000

/-- The claim of Theorem 1.1, strong form: the ratio is at most `0.63005` at arbitrarily large radii. -/
def FrequentlyClaim : Prop :=
  ∀ f : ℂ → ℂ, IsTranscendentalEntire f →
    ∃ᶠ r in atTop, maxTerm f r ≤ (12601 / 20000 : ℝ) * maxModulus f r

/-- The claim of Theorem 1.1. -/
def LiminfClaim : Prop :=
  ∀ f : ℂ → ℂ, IsTranscendentalEntire f →
    liminf (fun r => maxTerm f r / maxModulus f r) atTop ≤ 12601 / 20000

/-- The consequence `B ≤ 0.63005`. -/
def BClaim : Prop := B ≤ 12601 / 20000

end Mt51a
