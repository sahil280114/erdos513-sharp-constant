/-
Odd-angle polynomial identity in Section2 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance.
-/
import Erdos513.Theta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace Erdos513.Theta

theorem cos_add_sub_recurrence (a b : ℝ) :
    Real.cos (a + b) = 2 * Real.cos a * Real.cos b - Real.cos (a - b) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

/-- The recurrence used in the paper is exactly the odd-angle cosine identity. -/
theorem cos_odd (n : ℕ) (x : ℝ) :
    Real.cos ((2 * (n : ℝ) + 1) * x) =
      Real.cos x * oddCosine n (Real.cos x ^ 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [oddCosine]
  | one =>
      norm_num [oddCosine]
      rw [Real.cos_three_mul]
      ring
  | more n h0 h1 =>
      have hrec := cos_add_sub_recurrence ((2 * ((n : ℝ) + 1) + 1) * x) (2 * x)
      have ha : (2 * ((n : ℝ) + 1) + 1) * x + 2 * x =
          (2 * ((n : ℝ) + 2) + 1) * x := by ring
      have hb : (2 * ((n : ℝ) + 1) + 1) * x - 2 * x =
          (2 * (n : ℝ) + 1) * x := by ring
      rw [ha, hb, Real.cos_two_mul, h0] at hrec
      push_cast at h1 ⊢
      rw [h1] at hrec
      rw [oddCosine]
      nlinarith [hrec]

theorem oddCosine_at_one (n : ℕ) : oddCosine n 1 = 1 := by
  have h := cos_odd n 0
  simpa using h.symm

/-- Squared cosine always lies in the interval used by the certificate. -/
theorem cos_sq_mem (x : ℝ) : Real.cos x ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]

end Erdos513.Theta
