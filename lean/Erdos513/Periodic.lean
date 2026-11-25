/-
Finite-window periodic closing used in Section 12 of Howe--Huffman--Kohlmeyer--Kruer,
Hexagon 2611.00583v1. New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

namespace Erdos513.Periodic

variable {α : Type*}

/-- The length `n` forward window of an infinite word. -/
def window (u : ℕ → α) (n k : ℕ) : Fin n → α := fun i => u (k + i.val)

/-- A word over a finite alphabet has two equal windows at distinct ordered positions. -/
theorem exists_repeated_window [Finite α] (u : ℕ → α) (n : ℕ) :
    ∃ p q : ℕ, p < q ∧ window u n p = window u n q := by
  obtain ⟨p, q, hpq, hw⟩ := Finite.exists_ne_map_eq_of_infinite (window u n)
  rcases lt_or_gt_of_ne hpq with h | h
  · exact ⟨p, q, h, hw⟩
  · exact ⟨q, p, h, hw.symm⟩

/-- Repeat the segment beginning at `p` with period `L`. -/
def repeatSegment (u : ℕ → α) (p L : ℕ) (k : ℕ) : α := u (p + k % L)

theorem repeatSegment_periodic (u : ℕ → α) (p L k : ℕ) :
    repeatSegment u p L (k + L) = repeatSegment u p L k := by
  simp [repeatSegment, Nat.add_mod_right]

/-- Equal boundary windows justify wrapping any window around the repeated segment. -/
theorem wrap_eq (u : ℕ → α) {p L n : ℕ} (hL : 0 < L)
    (hw : window u n p = window u n (p + L)) :
    ∀ t, t < L + n → u (p + t) = u (p + t % L) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
      intro ht
      by_cases hsmall : t < L
      · simp [Nat.mod_eq_of_lt hsmall]
      · have hle : L ≤ t := Nat.le_of_not_gt hsmall
        have hsub : t - L < n := by omega
        have hboundary := congrFun hw (⟨t - L, hsub⟩ : Fin n)
        simp only [window] at hboundary
        have hsum : p + L + (t - L) = p + t := by omega
        rw [hsum] at hboundary
        have hsmaller : t - L < t := by omega
        have hrange : t - L < L + n := by omega
        have hmod : (t - L) % L = t % L := by
          calc
            (t - L) % L = (t - L + L) % L := (Nat.add_mod_right _ _).symm
            _ = t % L := by rw [Nat.sub_add_cancel hle]
        exact hboundary.symm.trans ((ih (t - L) hsmaller hrange).trans (by rw [hmod]))

theorem repeatSegment_window (u : ℕ → α) {p L n : ℕ} (hL : 0 < L)
    (hw : window u n p = window u n (p + L)) (k : ℕ) :
    window (repeatSegment u p L) n k = window u n (p + k % L) := by
  funext i
  have hrange : k % L + i.val < L + n := by
    have := Nat.mod_lt k hL
    have := i.isLt
    omega
  have hwrap := wrap_eq u hL hw (k % L + i.val) hrange
  simpa [window, repeatSegment, Nat.add_assoc, Nat.add_mod] using hwrap.symm

/-- Every local constraint obeyed by an infinite finite-alphabet word is obeyed by
some periodic word. This is the combinatorial core of the paper's closing argument. -/
theorem exists_periodic_with_same_windows [Finite α] (u : ℕ → α) (n : ℕ) :
    ∃ (L : ℕ) (v : ℕ → α), 0 < L ∧
      (∀ k, v (k + L) = v k) ∧
      (∀ k, ∃ j, window v n k = window u n j) := by
  obtain ⟨p, q, hpq, hw⟩ := exists_repeated_window u n
  have hL : 0 < q - p := Nat.sub_pos_of_lt hpq
  have hsum : p + (q - p) = q := by omega
  have hboundary : window u n p = window u n (p + (q - p)) := by
    simpa [hsum] using hw
  refine ⟨q - p, repeatSegment u p (q - p), hL, ?_, ?_⟩
  · exact repeatSegment_periodic u p (q - p)
  · intro k
    exact ⟨p + k % (q - p), repeatSegment_window u hL hboundary k⟩

theorem exists_periodic_satisfying [Finite α] (u : ℕ → α) (n : ℕ)
    (P : (Fin n → α) → Prop) (hu : ∀ k, P (window u n k)) :
    ∃ (L : ℕ) (v : ℕ → α), 0 < L ∧
      (∀ k, v (k + L) = v k) ∧ (∀ k, P (window v n k)) := by
  obtain ⟨L, v, hL, hv, hw⟩ := exists_periodic_with_same_windows u n
  refine ⟨L, v, hL, hv, ?_⟩
  intro k
  obtain ⟨j, hj⟩ := hw k
  rw [hj]
  exact hu j

end Erdos513.Periodic
