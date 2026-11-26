/-
Elementary order arithmetic for the residues of the exterior gaps modulo the
middle gap: nonvanishing, distinctness, the ratio ceilings read off the
additive orders, and order bounds for multiples.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 9.2. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). New formalization prepared with AI assistance.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace Erdos513.ResidueClass

/-- A gap `0<d<E` is nonzero modulo `E`. -/
theorem natCast_ne_zero {E d : ℕ} (hd : 0 < d) (hdE : d < E) : (d : ZMod E) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hd hdE

/-- The two exterior gaps sum to zero modulo `E` only if `d+D=E`. -/
theorem natCast_add_ne_zero {E d D : ℕ} (hd : 0 < d) (hdE : d < E) (hDE : D < E)
    (hne : d+D ≠ E) : (d : ZMod E)+(D : ZMod E) ≠ 0 := by
  rw [← Nat.cast_add,Ne,ZMod.natCast_eq_zero_iff]
  rintro ⟨k,hk⟩
  rcases Nat.lt_or_ge k 1 with h0 | h1
  · have hk0 : k = 0 := by omega
    subst hk0
    omega
  · rcases Nat.lt_or_ge k 2 with h2 | h2
    · have hk1 : k = 1 := by omega
      subst hk1
      omega
    · have h3 : E*2 ≤ E*k := Nat.mul_le_mul_left E h2
      omega

/-- `d+D=E` makes the two exterior residues coincide. -/
theorem natCast_add_eq_zero {E d D : ℕ} (h : d+D = E) : (d : ZMod E)+(D : ZMod E) = 0 := by
  rw [← Nat.cast_add,h]
  exact ZMod.natCast_self E

/-- A nonzero element of a finite group has order at least two. -/
theorem two_le_addOrderOf {G : Type*} [AddGroup G] [Finite G] {x : G} (hx : x ≠ 0) :
    2 ≤ addOrderOf x := by
  have h0 : 0 < addOrderOf x := addOrderOf_pos x
  have h1 : addOrderOf x ≠ 1 := fun h => hx (AddMonoid.addOrderOf_eq_one_iff.mp h)
  omega

/-- Ceiling from the additive order: if the order of `d` modulo `E` is at most
`k+1`, then `d/E ≤ k/(k+1)`. -/
theorem ceiling_of_order {E d k : ℕ} [NeZero E] (hdE : d < E)
    (ha : addOrderOf (d : ZMod E) ≤ k+1) : (k+1)*d ≤ k*E := by
  have ha0 : 0 < addOrderOf (d : ZMod E) := addOrderOf_pos _
  have hz : ((addOrderOf (d : ZMod E)*d : ℕ) : ZMod E) = 0 := by
    rw [Nat.cast_mul,← nsmul_eq_mul]
    exact addOrderOf_nsmul_eq_zero _
  obtain ⟨c,hc⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
  generalize addOrderOf (d : ZMod E) = a at ha ha0 hc
  have hca : c+1 ≤ a := by
    by_contra hcon
    have hac : a ≤ c := by omega
    have h1 : E*a ≤ E*c := Nat.mul_le_mul_left E hac
    have h2 : a*d < a*E := mul_lt_mul_of_pos_left hdE ha0
    nlinarith
  by_contra hcon
  have hcon' : k*E+1 ≤ (k+1)*d := by omega
  have h1 : (k+1)*E*(c+1) ≤ (k+1)*E*a := Nat.mul_le_mul_left _ hca
  have h2 : E*a ≤ E*(k+1) := Nat.mul_le_mul_left _ ha
  have h3 : (k*E+1)*a ≤ (k+1)*d*a := Nat.mul_le_mul_right _ hcon'
  have h4 : (k+1)*d*a = (k+1)*E*c := by
    calc (k+1)*d*a = (k+1)*(a*d) := by ring
      _ = (k+1)*(E*c) := by rw [hc]
      _ = (k+1)*E*c := by ring
  nlinarith

/-- A multiple by two or three of an element of order at least ten still has
order at least four. -/
theorem four_le_addOrderOf_nsmul {G : Type*} [AddGroup G] [Finite G] (x : G) {o : ℕ}
    (ho0 : 0 < o) (ho : o ≤ 3) (hx : 10 ≤ addOrderOf x) : 4 ≤ addOrderOf (o • x) := by
  have hpos : 0 < addOrderOf (o • x) := addOrderOf_pos _
  have hdvd : addOrderOf x ∣ o*addOrderOf (o • x) := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [mul_nsmul]
    exact addOrderOf_nsmul_eq_zero _
  have hle := Nat.le_of_dvd (Nat.mul_pos ho0 hpos) hdvd
  have hmul : o*addOrderOf (o • x) ≤ 3*addOrderOf (o • x) := Nat.mul_le_mul_right _ ho
  omega

/-- The order of a multiple is at most the order of the element. -/
theorem addOrderOf_le_of_eq_nsmul {G : Type*} [AddGroup G] [Finite G] {x j : G} (k : ℕ)
    (h : x = k • j) : addOrderOf x ≤ addOrderOf j := by
  rw [h]
  exact Nat.le_of_dvd (addOrderOf_pos j) (addOrderOf_smul_dvd k)

/-- Small multiples of an element of order at least four do not vanish. -/
theorem natCast_mul_ne_zero {N : ℕ} (x : ZMod N) {k : ℕ} (hk0 : k ≠ 0)
    (hk : k < addOrderOf x) : (k : ZMod N)*x ≠ 0 := by
  rw [← nsmul_eq_mul]
  exact nsmul_ne_zero_of_lt_addOrderOf hk0 hk

end Erdos513.ResidueClass
