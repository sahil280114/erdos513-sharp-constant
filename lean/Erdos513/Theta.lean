/-
The He--Tang family used in Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance. Apache License 2.0.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

namespace Erdos513.Theta

open scoped BigOperators

/-- The paper's triangular exponent, expressed through a binomial coefficient. -/
def triangular (n : ℕ) : ℕ := (n + 1).choose 2

theorem triangular_eq (n : ℕ) : triangular n = n * (n + 1) / 2 := by
  simp [triangular, Nat.choose_two_right, Nat.mul_comm]

@[simp] theorem triangular_zero : triangular 0 = 0 := by decide

theorem triangular_succ (n : ℕ) : triangular (n + 1) = triangular n + (n + 1) := by
  unfold triangular
  calc
    (n + 1 + 1).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 :=
      Nat.choose_succ_succ (n + 1) 1
    _ = (n + 1).choose 2 + (n + 1) := by rw [Nat.choose_one_right, Nat.add_comm]

theorem le_triangular (n : ℕ) : n ≤ triangular n := by
  induction n with
  | zero => simp
  | succ n ih => rw [triangular_succ]; omega

/-- Rational parametrization of the upper-left unit semicircle. -/
noncomputable def arc (t : ℝ) : ℂ :=
  ⟨(t ^ 2 - 1) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩

theorem normSq_arc (t : ℝ) : Complex.normSq (arc t) = 1 := by
  have h : (1 + t ^ 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  rw [Complex.normSq_apply]
  dsimp [arc]
  field_simp [h]
  <;> ring

@[simp] theorem norm_arc (t : ℝ) : ‖arc t‖ = 1 := by
  have h := normSq_arc t
  rw [Complex.normSq_eq_norm_sq] at h
  have hn := norm_nonneg (arc t)
  nlinarith

theorem arc_ne_zero (t : ℝ) : arc t ≠ 0 := by
  intro h
  have hn := norm_arc t
  simp [h] at hn

/-- Taylor coefficients of the extremizing family. -/
noncomputable def coefficient (q t : ℝ) (n : ℕ) : ℂ :=
  (q : ℂ) ^ triangular n * arc t ^ (n.choose 2)

theorem coefficient_succ (q t : ℝ) (n : ℕ) :
    coefficient q t (n + 1) =
      coefficient q t n * (q : ℂ) ^ (n + 1) * arc t ^ n := by
  simp only [coefficient, triangular_succ, Nat.choose_succ_succ,
    Nat.choose_one_right, pow_add]
  ring

theorem norm_coefficient (q t : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    ‖coefficient q t n‖ = q ^ triangular n := by
  simp [coefficient, norm_mul, norm_pow, Complex.norm_real, abs_of_nonneg hq]

theorem coefficient_ne_zero (q t : ℝ) (hq : 0 < q) (n : ℕ) :
    coefficient q t n ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [norm_coefficient q t hq.le]
  exact ne_of_gt (pow_pos hq _)

theorem coefficient_curvature_mul (q t : ℝ) (n : ℕ) :
    coefficient q t n * coefficient q t (n + 2) =
      ((q : ℂ) * arc t) * coefficient q t (n + 1) ^ 2 := by
  rw [show n + 2 = (n + 1) + 1 by omega, coefficient_succ,
    coefficient_succ]
  simp only [pow_succ]
  ring

/-- The actual entire-function candidate, before its analytic properties are established. -/
noncomputable def entire (q t : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, coefficient q t n * z ^ n

/-- Odd-cosine recurrence from Theorem1.1. -/
def oddCosine : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, y => 4 * y - 3
  | n + 2, y => (4 * y - 2) * oddCosine (n + 1) y - oddCosine n y

noncomputable def innerSeries (q t y : ℝ) : ℂ :=
  ∑' n : ℕ, ((q : ℂ) * arc t) ^ triangular n * (oddCosine n y : ℂ)

/-- `R(q,t,y)` in the manuscript. -/
noncomputable def squaredValue (q t y : ℝ) : ℝ :=
  4 * y * Complex.normSq (innerSeries q t y)

noncomputable def activeNorm (q t : ℝ) : ℝ := Real.sqrt (squaredValue q t 1)

end Erdos513.Theta
