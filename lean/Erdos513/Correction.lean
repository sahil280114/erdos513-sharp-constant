import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Correction to the short-relation classification for Erdős 513

Howe, Huffman, Kohlmeyer and Kruer, *The sharp constant in the Erdős maximum-term
problem*, Hexagon 2611.00583v1, Section 9.2, incorrectly classifies the relation
`u + 2 • v = 0` as arithmetic-progression type.  It is sparse `{0, v, 3 • v}`
type after an affine reflection.  These declarations formalize that correction
and its order hypothesis, together with an explicit counterexample to the
arithmetic-progression classification.  They do not assert the analytic
maximum-term theorem.
-/

namespace Erdos513

section AdditiveCorrection

variable {G : Type*} [AddCommGroup G] {u v : G}

/-- The point whose relation was misclassified is the negative double of the step. -/
theorem sameSignRelation_eq_neg_double (h : u + 2 • v = 0) :
    u = -(2 • v) := by
  exact eq_neg_of_add_eq_zero_left h

/-- The affine reflection used in the corrected classification sends `u` to `3v`. -/
theorem sameSignRelation_reflect (h : u + 2 • v = 0) :
    v - u = 3 • v := by
  rw [sameSignRelation_eq_neg_double h]
  simp only [sub_neg_eq_add]
  abel

/-- Corrected residue pattern, valid in every additive commutative group. -/
theorem sameSignRelation_reflection_image (h : u + 2 • v = 0) :
    (fun r : G => v - r) '' ({0, u, v} : Set G) = {0, v, 3 • v} := by
  simp [Set.image_insert_eq, sameSignRelation_reflect h, Set.insert_comm, Set.pair_comm]

/-- The reflection is an involution, so it loses no residue or equality information. -/
theorem affineReflection_involutive (v : G) :
    Function.Involutive (fun r : G => v - r) := by
  intro r
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
  abel

/-- The order of the old exterior character divides the order of the sparse step. -/
theorem sameSignRelation_order_dvd (h : u + 2 • v = 0) :
    addOrderOf u ∣ addOrderOf v := by
  rw [sameSignRelation_eq_neg_double h, addOrderOf_neg]
  exact addOrderOf_smul_dvd 2

/-- Finite positive step order bounds both original character orders. -/
theorem sameSignRelation_order_max (h : u + 2 • v = 0)
    (hv : 0 < addOrderOf v) :
    max (addOrderOf u) (addOrderOf v) = addOrderOf v := by
  exact max_eq_right (Nat.le_of_dvd hv (sameSignRelation_order_dvd h))

/-- The order-at-least-ten hypothesis of the existing sparse estimate is preserved. -/
theorem sameSignRelation_step_order_at_least (h : u + 2 • v = 0)
    (hv : 0 < addOrderOf v) {b : ℕ}
    (hb : b ≤ max (addOrderOf u) (addOrderOf v)) :
    b ≤ addOrderOf v := by
  simpa only [sameSignRelation_order_max h hv] using hb

/-- In a finite group the positive-order premise is automatic. -/
theorem sameSignRelation_finite_step_order_at_least [Finite G]
    (h : u + 2 • v = 0) {b : ℕ}
    (hb : b ≤ max (addOrderOf u) (addOrderOf v)) :
    b ≤ addOrderOf v :=
  sameSignRelation_step_order_at_least h (addOrderOf_pos v) hb

end AdditiveCorrection

/-- A three-point set is an arithmetic progression only if one of its points is a midpoint. -/
def HasMidpointAmong {G : Type*} [AddCommGroup G] (a b c : G) : Prop :=
  2 • a = b + c ∨ 2 • b = a + c ∨ 2 • c = a + b

/-- Exact relation witnessing the error in v1. -/
theorem mod13_same_sign_relation :
    (1 : ZMod 13) + 2 • (6 : ZMod 13) = 0 := by decide

/-- The residue triple `{0,1,6}` is not of arithmetic-progression type. -/
theorem mod13_no_midpoint :
    ¬ HasMidpointAmong (0 : ZMod 13) 1 6 := by
  unfold HasMidpointAmong
  decide

/-- The three residues in the counterexample are pairwise distinct. -/
theorem mod13_distinct :
    (0 : ZMod 13) ≠ 1 ∧ (0 : ZMod 13) ≠ 6 ∧ (1 : ZMod 13) ≠ 6 := by
  decide

/-- The witness is not any translate of a three-term arithmetic progression.
This finite statement checks every starting point and common difference. -/
theorem mod13_not_affine_AP :
    ¬ ∃ a d : ZMod 13,
      ({0, 1, 6} : Finset (ZMod 13)) = {a, a + d, a + 2 • d} := by
  decide

/-- Both exterior characters satisfy the large-order part of the classification. -/
theorem mod13_orders :
    addOrderOf (1 : ZMod 13) = 13 ∧ addOrderOf (6 : ZMod 13) = 13 := by
  constructor
  · exact ZMod.addOrderOf_one 13
  · change addOrderOf ((6 : ℕ) : ZMod 13) = 13
    rw [ZMod.addOrderOf_coe 6 (by decide : (13 : ℕ) ≠ 0)]
    norm_num

/-- The corrected affine image in the concrete counterexample. -/
theorem mod13_sparse_reflection :
    (fun r : ZMod 13 => 6 - r) '' ({0, 1, 6} : Set (ZMod 13)) =
      {0, 6, 3 • (6 : ZMod 13)} :=
  sameSignRelation_reflection_image mod13_same_sign_relation

end Erdos513
