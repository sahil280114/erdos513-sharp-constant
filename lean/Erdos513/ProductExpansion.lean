/-
Ordered complex-product expansions with exact finite remainders.

For the Section 12 variations in Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1. The proofs use finite algebra and endpoint norm bounds;
no integral Taylor remainder formula is assumed.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace Erdos513.ProductExpansion

abbrev Factor := ℂ × ℂ

noncomputable def full (xs : List Factor) : ℂ :=
  (xs.map fun p => p.1 + p.2).prod

noncomputable def base (xs : List Factor) : ℂ :=
  (xs.map Prod.fst).prod

noncomputable def linear : List Factor → ℂ
  | [] => 0
  | p :: xs => p.1 * linear xs + p.2 * base xs

noncomputable def quadratic : List Factor → ℂ
  | [] => 0
  | p :: xs => p.1 * quadratic xs + p.2 * linear xs

/-- `remainder xs r` is the part of the product of perturbation degree at least
`r`, kept in a telescoping form that only uses the two endpoint radii. -/
noncomputable def remainder : List Factor → ℕ → ℂ
  | [], 0 => 1
  | [], _ + 1 => 0
  | p :: xs, 0 => (p.1 + p.2) * remainder xs 0
  | p :: xs, r + 1 => p.1 * remainder xs (r + 1) + p.2 * remainder xs r

@[simp] theorem remainder_zero (xs : List Factor) : remainder xs 0 = full xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp [remainder, full, ih]

theorem remainder_one (xs : List Factor) : remainder xs 1 = full xs - base xs := by
  induction xs with
  | nil => simp [remainder, full, base]
  | cons p xs ih =>
      simp only [remainder, ih, remainder_zero, full, base, List.map_cons, List.prod_cons]
      ring

theorem remainder_two (xs : List Factor) :
    remainder xs 2 = full xs - base xs - linear xs := by
  induction xs with
  | nil => simp [remainder, full, base, linear]
  | cons p xs ih =>
      change p.1 * remainder xs 2 + p.2 * remainder xs 1 = _
      rw [ih, remainder_one]
      simp only [full, base, linear, List.map_cons, List.prod_cons]
      ring

theorem remainder_three (xs : List Factor) :
    remainder xs 3 = full xs - base xs - linear xs - quadratic xs := by
  induction xs with
  | nil => simp [remainder, full, base, linear, quadratic]
  | cons p xs ih =>
      change p.1 * remainder xs 3 + p.2 * remainder xs 2 = _
      rw [ih, remainder_two]
      simp only [full, base, linear, quadratic, List.map_cons, List.prod_cons]
      ring

/-- The coefficient multiplying a product remainder of order `r`. Natural
subtraction causes no ambiguity when `m<r`, because the binomial vanishes. -/
noncomputable def weight (R : ℝ) (m r : ℕ) : ℝ :=
  (m.choose r : ℝ) * R ^ (m - r)

theorem weight_nonneg {R : ℝ} (hR : 0 ≤ R) (m r : ℕ) : 0 ≤ weight R m r := by
  unfold weight
  positivity

@[simp] theorem weight_zero (R : ℝ) (m : ℕ) : weight R m 0 = R ^ m := by
  simp [weight]

@[simp] theorem weight_nil_succ (R : ℝ) (r : ℕ) : weight R 0 (r + 1) = 0 := by
  simp [weight]

theorem weight_succ_succ (R : ℝ) (m r : ℕ) :
    weight R (m + 1) (r + 1) = R * weight R m (r + 1) + weight R m r := by
  unfold weight
  rw [Nat.choose_succ_succ, Nat.cast_add]
  by_cases h : r + 1 ≤ m
  · have he : m - r = (m - (r + 1)) + 1 := by omega
    have he' : m + 1 - (r + 1) = m - r := by omega
    rw [he', he, pow_succ]
    ring
  · have hz : m.choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [hz, Nat.cast_zero, add_zero, zero_mul, mul_zero, zero_add]
    rw [show m + 1 - (r + 1) = m - r by omega]

/-- Endpoint bounds are used separately: both the base factor and its perturbed
value are at most `R`, while the perturbation is at most `e`. -/
def Bounds (xs : List Factor) (R e : ℝ) : Prop :=
  ∀ p ∈ xs, ‖p.1‖ ≤ R ∧ ‖p.1 + p.2‖ ≤ R ∧ ‖p.2‖ ≤ e

theorem norm_remainder_le {xs : List Factor} {R e : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e) (hxs : Bounds xs R e) (r : ℕ) :
    ‖remainder xs r‖ ≤ weight R xs.length r * e ^ r := by
  induction xs generalizing r with
  | nil =>
      cases r <;> simp [remainder, weight]
  | cons p xs ih =>
      have hp := hxs p (by simp)
      have hs : Bounds xs R e := fun q hq => hxs q (by simp [hq])
      cases r with
      | zero =>
          change ‖(p.1 + p.2) * remainder xs 0‖ ≤ _
          rw [norm_mul]
          have hi := ih hs 0
          simp only [weight_zero, pow_zero, mul_one] at hi ⊢
          calc
            _ ≤ R * R ^ xs.length := mul_le_mul hp.2.1 hi (norm_nonneg _) hR
            _ = R ^ (p :: xs).length := by simp [pow_succ, mul_comm]
      | succ r =>
          change ‖p.1 * remainder xs (r + 1) + p.2 * remainder xs r‖ ≤ _
          have ha := mul_le_mul hp.1 (ih hs (r + 1)) (norm_nonneg _) hR
          have hb := mul_le_mul hp.2.2 (ih hs r) (norm_nonneg _) he
          calc
            _ ≤ ‖p.1 * remainder xs (r + 1)‖ + ‖p.2 * remainder xs r‖ :=
              norm_add_le _ _
            _ ≤ R * (weight R xs.length (r + 1) * e ^ (r + 1)) +
                e * (weight R xs.length r * e ^ r) := by
              simpa only [norm_mul] using add_le_add ha hb
            _ = weight R (p :: xs).length (r + 1) * e ^ (r + 1) := by
              rw [List.length_cons, weight_succ_succ, pow_succ]
              ring

theorem norm_full_le {xs : List Factor} {R e : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e) (hxs : Bounds xs R e) :
    ‖full xs‖ ≤ R ^ xs.length := by
  simpa using norm_remainder_le hR he hxs 0

theorem norm_full_sub_base_le {xs : List Factor} {R e : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e) (hxs : Bounds xs R e) :
    ‖full xs - base xs‖ ≤ weight R xs.length 1 * e := by
  simpa [remainder_one] using norm_remainder_le hR he hxs 1

theorem norm_second_remainder_le {xs : List Factor} {R e : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e) (hxs : Bounds xs R e) :
    ‖full xs - base xs - linear xs‖ ≤ weight R xs.length 2 * e ^ 2 := by
  simpa only [remainder_two] using norm_remainder_le hR he hxs 2

theorem norm_third_remainder_le {xs : List Factor} {R e : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e) (hxs : Bounds xs R e) :
    ‖full xs - base xs - linear xs - quadratic xs‖ ≤
      weight R xs.length 3 * e ^ 3 := by
  simpa only [remainder_three] using norm_remainder_le hR he hxs 3

end Erdos513.ProductExpansion
