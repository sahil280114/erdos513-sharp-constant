import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Tactic

/-! Soundness of Bernstein upper certificates on a closed real interval. -/
namespace Erdos513.Certificates

open Polynomial
open scoped BigOperators

theorem bernstein_eval_nonneg (n k : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (bernsteinPolynomial ℝ n k).eval x := by
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X,
    eval_sub, eval_one]
  positivity

theorem bernstein_eval_sum (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n+1), (bernsteinPolynomial ℝ n k).eval x = 1 := by
  have h := congrArg (fun p : ℝ[X] => p.eval x) (bernsteinPolynomial.sum ℝ n)
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_one] using h

theorem bernstein_combination_le (n : ℕ) (b : ℕ → ℝ) (bound x : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hb : ∀ k ∈ Finset.range (n+1), b k ≤ bound) :
    (∑ k ∈ Finset.range (n+1), b k * (bernsteinPolynomial ℝ n k).eval x) ≤ bound := by
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), bound * (bernsteinPolynomial ℝ n k).eval x := by
      exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hb k hk)
        (bernstein_eval_nonneg n k x hx hx1)
    _ = bound := by rw [← Finset.mul_sum, bernstein_eval_sum]; simp

theorem polynomial_bound_of_bernstein_representation (p : ℝ[X]) (n : ℕ)
    (b : ℕ → ℝ) (bound x : ℝ)
    (hp : p = ∑ k ∈ Finset.range (n+1), C (b k) * bernsteinPolynomial ℝ n k)
    (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hb : ∀ k ∈ Finset.range (n+1), b k ≤ bound) : p.eval x ≤ bound := by
  rw [hp]
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    using bernstein_combination_le n b bound x hx hx1 hb

end Erdos513.Certificates
