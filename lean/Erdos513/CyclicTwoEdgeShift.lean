/-
The cyclic input of the two-edge estimate of Section 8.1: the shift `j ↦ j+o`
fixes the character of a residue `w` with `o•w=0` and rotates the character of
`u` by a root of unity of order `addOrderOf (o•u) ≥ 4`, so that conditionally on
the first character the first three moments of the second vanish.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 8.1. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). New formalization prepared with AI assistance.
-/
import Erdos513.CyclicPeakBasic

namespace Erdos513.CyclicTwoEdgeShift

open Complex

variable {N : ℕ} [NeZero N]

/-- A sum that is multiplied by `ω ≠ 1` under a shift vanishes. -/
theorem sum_eq_zero_of_shift (f : ZMod N → ℂ) (s : ZMod N) (ω : ℂ) (hω : ω ≠ 1)
    (h : ∀ j, f (j+s) = ω*f j) : ∑ j : ZMod N, f j = 0 := by
  have hsum : ∑ j : ZMod N, f (j+s) = ∑ j : ZMod N, f j :=
    Equiv.sum_comp (Equiv.addRight s) f
  have h2 : ω*∑ j : ZMod N, f j = ∑ j : ZMod N, f j := by
    rw [Finset.mul_sum, ← hsum]
    exact Finset.sum_congr rfl (fun j _ => (h j).symm)
  have h3 : (ω-1)*∑ j : ZMod N, f j = 0 := by rw [sub_mul, one_mul, h2, sub_self]
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd (sub_eq_zero.mp h4) hω
  · exact h4

/-- Conditionally on the character of `w` (with `o•w=0`), the first three
moments of the character of `u` vanish when `4 ≤ addOrderOf (o•u)`. -/
theorem shift_vanish (u w : ZMod N) (o : ℕ) (how : o • w = 0)
    (hou : 4 ≤ addOrderOf (o • u)) (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (F : ℂ → ℂ) :
    ∑ j : ZMod N, (((N:ℝ)⁻¹:ℝ):ℂ)*
      (F (ZMod.stdAddChar (w*j))*(ZMod.stdAddChar (u*j))^k) = 0 := by
  have hws : w*(o:ZMod N) = 0 := by rw [mul_comm, ← nsmul_eq_mul]; exact how
  have hus : u*(o:ZMod N) = o • u := by rw [mul_comm, nsmul_eq_mul]
  have hω : (ZMod.stdAddChar (o • u):ℂ)^k ≠ 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    intro h
    have hk : k • (o • u) ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
    apply hk
    apply ZMod.injective_stdAddChar
    rw [h, AddChar.map_zero_eq_one]
  apply sum_eq_zero_of_shift _ (o:ZMod N) ((ZMod.stdAddChar (o • u))^k) hω
  intro j
  show (((N:ℝ)⁻¹:ℝ):ℂ)*(F (ZMod.stdAddChar (w*(j+(o:ZMod N))))*
      (ZMod.stdAddChar (u*(j+(o:ZMod N))))^k) =
    (ZMod.stdAddChar (o • u))^k*((((N:ℝ)⁻¹:ℝ):ℂ)*
      (F (ZMod.stdAddChar (w*j))*(ZMod.stdAddChar (u*j))^k))
  rw [mul_add w, mul_add u, hws, add_zero, hus, AddChar.map_add_eq_mul, mul_pow]
  ring

/-- Powers of a character at the additive order of its residue are trivial. -/
theorem stdAddChar_pow_of_nsmul_eq_zero (w : ZMod N) (o : ℕ) (how : o • w = 0) (j : ZMod N) :
    (ZMod.stdAddChar (w*j))^o = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← mul_assoc, ← nsmul_eq_mul, how, zero_mul,
    AddChar.map_zero_eq_one]

end Erdos513.CyclicTwoEdgeShift
