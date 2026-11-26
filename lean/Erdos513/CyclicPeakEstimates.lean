/-
Statements of the two Section 8.1 cyclic estimates that the peak models need
beyond the arithmetic-progression and sparse bounds: the relation-free
all-pairs bound and the two-edge bound. They are stated here as propositions
so that the residue classification can be built before, and independently of,
their proofs (`CyclicPeakRelationFree`, `CyclicPeakTwoEdge`).
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 8.1. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). New formalization prepared with AI assistance.
-/
import Erdos513.CyclicPeakBasic

namespace Erdos513.CyclicPeakEstimates

open Complex

/-- No nonzero integer relation `m u+n v=0` with `max(|m|,|n|,|m+n|) ≤ 3`. -/
def RelationFree {N : ℕ} (u v : ZMod N) : Prop :=
  ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → -3 ≤ m → m ≤ 3 → -3 ≤ n → n ≤ 3 → -3 ≤ m+n → m+n ≤ 3 →
    (m:ZMod N)*u+(n:ZMod N)*v ≠ 0

/-- The relation-free all-pairs estimate for three residues `0,u,v`
(loss `21(AB+AC+BC)/125`). -/
def RelationFreeEstimate : Prop :=
  ∀ (N : ℕ) [NeZero N] (u v : ZMod N), RelationFree u v → ∀ p q t : ℂ,
    (∑ j : ZMod N, (N:ℝ)⁻¹*‖p+q*ZMod.stdAddChar (u*j)+t*ZMod.stdAddChar (v*j)‖) ≤
      Real.sqrt (normSq p+normSq q+normSq t)-
        (21/125:ℝ)*(normSq p*normSq q+normSq p*normSq t+normSq q*normSq t)/
          (Real.sqrt (normSq p+normSq q+normSq t))^3

/-- The two-edge estimate centred at the residue `r0`: the character of
`r2-r1` has order `o` equal to two or three, and conditionally on it the
character of `r1-r0` has order `addOrderOf (o • (r1-r0))` at least four
(loss `A(B+C)/5`). -/
def TwoEdgeEstimate : Prop :=
  ∀ (N : ℕ) [NeZero N] (r0 r1 r2 : ZMod N) (o : ℕ), (o = 2 ∨ o = 3) →
    addOrderOf (r2-r1) = o → 4 ≤ addOrderOf (o • (r1-r0)) → ∀ p q t : ℂ,
    (∑ j : ZMod N, (N:ℝ)⁻¹*
      ‖p*ZMod.stdAddChar (r0*j)+q*ZMod.stdAddChar (r1*j)+t*ZMod.stdAddChar (r2*j)‖) ≤
      Real.sqrt (normSq p+normSq q+normSq t)-
        (1/5:ℝ)*(normSq p*normSq q+normSq p*normSq t)/
          (Real.sqrt (normSq p+normSq q+normSq t))^3

/-- Relation-freeness from the eighteen relations up to sign. -/
theorem relationFree_of_ne {N : ℕ} (u v : ZMod N)
    (hu1 : u ≠ 0) (hu2 : 2*u ≠ 0) (hu3 : 3*u ≠ 0)
    (hv1 : v ≠ 0) (hv2 : 2*v ≠ 0) (hv3 : 3*v ≠ 0)
    (hw1 : u-v ≠ 0) (hw2 : 2*(u-v) ≠ 0) (hw3 : 3*(u-v) ≠ 0)
    (h11 : u+v ≠ 0) (h12 : u+2*v ≠ 0) (h21 : 2*u+v ≠ 0)
    (h1m2 : u-2*v ≠ 0) (h2m1 : 2*u-v ≠ 0) (h1m3 : u-3*v ≠ 0) (h3m1 : 3*u-v ≠ 0)
    (h2m3 : 2*u-3*v ≠ 0) (h3m2 : 3*u-2*v ≠ 0) : RelationFree u v := by
  have key : ∀ m n : ℤ, 0 ≤ m → m ≤ 3 → -3 ≤ n → n ≤ 3 → -3 ≤ m+n → m+n ≤ 3 →
      (0 < m ∨ 0 < n) → (m:ZMod N)*u+(n:ZMod N)*v ≠ 0 := by
    intro m n hm0 hm3 hn0 hn3 hs0 hs3 hpos hrel
    interval_cases m <;> interval_cases n <;> first
      | omega
      | (push_cast at hrel
         first
          | exact hu1 (by linear_combination hrel)
          | exact hu2 (by linear_combination hrel)
          | exact hu3 (by linear_combination hrel)
          | exact hv1 (by linear_combination hrel)
          | exact hv2 (by linear_combination hrel)
          | exact hv3 (by linear_combination hrel)
          | exact hw1 (by linear_combination hrel)
          | exact hw2 (by linear_combination hrel)
          | exact hw3 (by linear_combination hrel)
          | exact h11 (by linear_combination hrel)
          | exact h12 (by linear_combination hrel)
          | exact h21 (by linear_combination hrel)
          | exact h1m2 (by linear_combination hrel)
          | exact h2m1 (by linear_combination hrel)
          | exact h1m3 (by linear_combination hrel)
          | exact h3m1 (by linear_combination hrel)
          | exact h2m3 (by linear_combination hrel)
          | exact h3m2 (by linear_combination hrel))
  intro m n hne hm0 hm3 hn0 hn3 hs0 hs3 hrel
  rcases lt_trichotomy m 0 with hm | hm | hm
  · exact key (-m) (-n) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (by push_cast; linear_combination -hrel)
  · subst hm
    rcases lt_or_gt_of_ne (show n ≠ 0 by omega) with hn | hn
    · exact key 0 (-n) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by omega)) (by push_cast; linear_combination -hrel)
    · exact key 0 n (by omega) (by omega) hn0 hn3 hs0 hs3 (Or.inr hn) hrel
  · exact key m n (by omega) hm3 hn0 hn3 hs0 hs3 (Or.inl hm) hrel

end Erdos513.CyclicPeakEstimates
