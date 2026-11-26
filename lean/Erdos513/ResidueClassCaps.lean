/-
Cyclic caps of the six three-component peak models on the residues `0,-x,y`
of the classes `F,H,G` modulo the middle gap (`x`, `y` the residues of the two
exterior gaps), from the order and relation facts of Section 9.2. The
relation-free all-pairs case and the two-edge cases take the corresponding
Section 8.1 estimates as explicit hypotheses (`CyclicPeakEstimates`).
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 8.1 and 9.2. Reused Lean foundations: Tejasvi
Singh Tomar (Apache-2.0). New formalization prepared with AI assistance.
-/
import Erdos513.CyclicPeakCaps
import Erdos513.ResidueClassOrders

namespace Erdos513.ResidueClass

open SurrogateNorms CyclicPeakCaps CyclicPeakEstimates
open scoped BigOperators

noncomputable section

variable {N : ℕ} [NeZero N]

theorem two_nsmul_eq_mul (a : ZMod N) : 2 • a = 2*a := by rw [two_nsmul,two_mul]

theorem three_nsmul_eq_mul (a : ZMod N) : 3 • a = 3*a := by
  simp only [nsmul_eq_mul,Nat.cast_ofNat]

/-- An element of order at least four has nonzero multiples by one, two, three. -/
theorem small_multiples_ne (w : ZMod N) (h : 4 ≤ addOrderOf w) :
    w ≠ 0 ∧ 2*w ≠ 0 ∧ 3*w ≠ 0 := by
  have h2 := natCast_mul_ne_zero w (k:=2) (by norm_num) (by omega)
  have h3 := natCast_mul_ne_zero w (k:=3) (by norm_num) (by omega)
  refine ⟨fun h0 => ?_,fun h0 => h2 (by exact_mod_cast h0),fun h0 => h3 (by exact_mod_cast h0)⟩
  rw [h0,addOrderOf_zero] at h
  omega

/-- A bound for the test `z 0+z 1 χ_u+z 2 χ_v` gives the cap on every translate. -/
theorem cap3_of_base (F : MagnitudeNorm (Fin 3)) (s u v : ZMod N)
    (h : ∀ z : Fin 3 → ℂ, (∑ j : ZMod N, (N:ℝ)⁻¹*
      ‖z 0+z 1*ZMod.stdAddChar (u*j)+z 2*ZMod.stdAddChar (v*j)‖) ≤ F.complex z) :
    Cap3 F s (s+u) (s+v) := by
  intro z
  refine le_trans (le_of_eq ?_) (h z)
  apply Finset.sum_congr rfl
  intro j _
  rw [CyclicPeakBasic.norm_translated_three]

theorem complete_cap_swap12 {eta : ℝ} (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) {x y w : ZMod N}
    (h : Cap3 (graphMagnitudeNorm admissible_completeKernel he0 he1) x y w) :
    Cap3 (graphMagnitudeNorm admissible_completeKernel he0 he1) x w y :=
  Cap3.swap12 (F:=graphMagnitudeNorm admissible_completeKernel he0 he1)
    (fun z => complete_swap12 eta z) h

theorem complete_cap_swap01 {eta : ℝ} (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) {x y w : ZMod N}
    (h : Cap3 (graphMagnitudeNorm admissible_completeKernel he0 he1) x y w) :
    Cap3 (graphMagnitudeNorm admissible_completeKernel he0 he1) y x w :=
  Cap3.swap01 (F:=graphMagnitudeNorm admissible_completeKernel he0 he1)
    (fun z => complete_swap01 eta z) h

theorem star_cap_swap12 {eta : ℝ} (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) {x y w : ZMod N}
    (h : Cap3 (graphMagnitudeNorm admissible_starKernel he0 he1) x y w) :
    Cap3 (graphMagnitudeNorm admissible_starKernel he0 he1) x w y :=
  Cap3.swap12 (F:=graphMagnitudeNorm admissible_starKernel he0 he1)
    (fun z => star_swap12 eta z) h

/-- Euclidean cap on `0,-x,y`: the three residues are distinct. -/
theorem cap_euclidean (he0 : (0:ℝ) ≤ 0) (he1 : (0:ℝ) ≤ 1/4) (x y : ZMod N)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x+y ≠ 0) :
    Cap3 (graphMagnitudeNorm admissible_completeKernel he0 he1) 0 (-x) y :=
  cap3_euclidean he0 he1 (fun h => hx (neg_eq_zero.mp h.symm)) (fun h => hy h.symm)
    (fun h => hxy (by linear_combination -h))

/-- Midpoint `F`: the residues `0,-x,x` with the middle one first. -/
theorem cap_apMiddleF (x : ZMod N) (hx : 7 ≤ addOrderOf x) :
    Cap3 apMagnitudeNorm 0 (-x) x :=
  (cap3_ap (-x) x hx).of_eq (by ring) rfl (by rw [two_nsmul_eq_mul]; ring)

/-- Midpoint `H`: the residues `-x,0,y` with `2x+y=0`, the middle one first. -/
theorem cap_apMiddleH (x y : ZMod N) (hrel : 2*x+y = 0) (hx : 7 ≤ addOrderOf x) :
    Cap3 apMagnitudeNorm (-x) 0 y :=
  (cap3_ap 0 (-x) (by rw [addOrderOf_neg]; exact hx)).of_eq (zero_add _).symm rfl
    (by rw [two_nsmul_eq_mul]; linear_combination hrel)

/-- Two edges at `F` on `0,-x,y`: the difference `x+y` of the exterior residues
has order two or three and one exterior residue has order at least ten. -/
theorem cap_twoEdgesF (hte : TwoEdgeEstimate) (he0 : (0:ℝ) ≤ 1/5) (he1 : (1/5:ℝ) ≤ 1/4)
    (x y : ZMod N) (hxy : x+y ≠ 0) (hs : addOrderOf (x+y) ≤ 3)
    (hmax : 10 ≤ addOrderOf x ∨ 10 ≤ addOrderOf y) :
    Cap3 (graphMagnitudeNorm admissible_starKernel he0 he1) 0 (-x) y := by
  have h2 : 2 ≤ addOrderOf (x+y) := two_le_addOrderOf hxy
  have hδ : addOrderOf (y-(-x)) = addOrderOf (x+y) := by rw [sub_neg_eq_add,add_comm]
  have hχ : 4 ≤ addOrderOf (addOrderOf (x+y) • (-x-0)) := by
    rw [sub_zero]
    rcases hmax with h | h
    · exact four_le_addOrderOf_nsmul (-x) (by omega) hs (by rw [addOrderOf_neg]; exact h)
    · have e : addOrderOf (x+y) • (-x) = addOrderOf (x+y) • y := by
        have h0 : addOrderOf (x+y) • (x+y) = 0 := addOrderOf_nsmul_eq_zero _
        simp only [nsmul_eq_mul] at h0 ⊢
        linear_combination -h0
      rw [e]
      exact four_le_addOrderOf_nsmul y (by omega) hs h
  exact cap3_star hte he0 he1 0 (-x) y (addOrderOf (x+y)) (by omega) hδ hχ

/-- Two edges at `G` on `y,-x,0`: `x` has order two or three, `y` at least ten. -/
theorem cap_twoEdgesG (hte : TwoEdgeEstimate) (he0 : (0:ℝ) ≤ 1/5) (he1 : (1/5:ℝ) ≤ 1/4)
    (x y : ZMod N) (hx0 : x ≠ 0) (hx : addOrderOf x ≤ 3) (hy : 10 ≤ addOrderOf y) :
    Cap3 (graphMagnitudeNorm admissible_starKernel he0 he1) y (-x) 0 := by
  have h2 : 2 ≤ addOrderOf x := two_le_addOrderOf hx0
  have hδ : addOrderOf (-x-0) = addOrderOf x := by rw [sub_zero,addOrderOf_neg]
  have hχ : 4 ≤ addOrderOf (addOrderOf x • (0-y)) := by
    rw [zero_sub]
    exact four_le_addOrderOf_nsmul (-y) (by omega) hx (by rw [addOrderOf_neg]; exact hy)
  exact star_cap_swap12 he0 he1
    (cap3_star hte he0 he1 y 0 (-x) (addOrderOf x) (by omega) hδ hχ)

/-- All pairs on `0,-x,y`: both exterior orders at least four, one at least
ten, the difference `x+y` of order at least four, and neither `F`, `H` nor `G`
a midpoint. The six sparse relations use the existing bounds; the remaining
case is relation-free. -/
theorem cap_allPairs (hrf : RelationFreeEstimate) (he0 : (0:ℝ) ≤ 21/125)
    (he1 : (21/125:ℝ) ≤ 1/4) (x y : ZMod N)
    (hx : 4 ≤ addOrderOf x) (hy : 4 ≤ addOrderOf y)
    (hmax : 10 ≤ addOrderOf x ∨ 10 ≤ addOrderOf y) (hs : 4 ≤ addOrderOf (x+y))
    (hF : x ≠ y) (hH : 2*x+y ≠ 0) (hG : x+2*y ≠ 0) :
    Cap3 (graphMagnitudeNorm admissible_completeKernel he0 he1) 0 (-x) y := by
  by_cases r1 : x = 2*y
  · have hrel : -x+2 • y = 0 := by rw [two_nsmul_eq_mul]; linear_combination -r1
    have hr : 10 ≤ max (addOrderOf (-x)) (addOrderOf y) := by
      rw [addOrderOf_neg]
      exact le_max_iff.mpr hmax
    exact (cap3_of_base (graphMagnitudeNorm admissible_completeKernel he0 he1) 0 (-x) y
      (fun z => SurrogateCyclicCaps.corrected_all_pairs_cap (-x) y hrel hr z)).of_eq
      rfl (zero_add _).symm (zero_add _).symm
  by_cases r2 : y = 2*x
  · have hrel : y+2 • (-x) = 0 := by rw [two_nsmul_eq_mul]; linear_combination r2
    have hr : 10 ≤ max (addOrderOf y) (addOrderOf (-x)) := by
      rw [addOrderOf_neg]
      exact le_max_iff.mpr hmax.symm
    exact complete_cap_swap12 he0 he1
      ((cap3_of_base (graphMagnitudeNorm admissible_completeKernel he0 he1) 0 y (-x)
        (fun z => SurrogateCyclicCaps.corrected_all_pairs_cap y (-x) hrel hr z)).of_eq
        rfl (zero_add _).symm (zero_add _).symm)
  by_cases r3 : x+3*y = 0
  · have e : -x = 3 • y := by rw [three_nsmul_eq_mul]; linear_combination -r3
    have hle : addOrderOf x ≤ addOrderOf y := by
      have h := addOrderOf_le_of_eq_nsmul 3 e
      rwa [addOrderOf_neg] at h
    have hord : 10 ≤ addOrderOf y := by rcases hmax with h | h <;> omega
    exact complete_cap_swap12 he0 he1
      ((cap3_sparse he0 he1 0 y hord).of_eq rfl (zero_add _).symm (by rw [zero_add]; exact e))
  by_cases r4 : 3*x+y = 0
  · have e : y = 3 • (-x) := by rw [three_nsmul_eq_mul]; linear_combination r4
    have hle : addOrderOf y ≤ addOrderOf x := by
      have h := addOrderOf_le_of_eq_nsmul 3 e
      rwa [addOrderOf_neg] at h
    have hord : 10 ≤ addOrderOf (-x) := by
      rw [addOrderOf_neg]
      rcases hmax with h | h <;> omega
    exact (cap3_sparse he0 he1 0 (-x) hord).of_eq rfl (zero_add _).symm
      (by rw [zero_add]; exact e)
  by_cases r5 : 2*x+3*y = 0
  · have e1 : x = 3 • (x+y) := by rw [three_nsmul_eq_mul]; linear_combination -r5
    have e2 : -y = 2 • (x+y) := by rw [two_nsmul_eq_mul]; linear_combination -r5
    have hle1 : addOrderOf x ≤ addOrderOf (x+y) := addOrderOf_le_of_eq_nsmul 3 e1
    have hle2 : addOrderOf y ≤ addOrderOf (x+y) := by
      have h := addOrderOf_le_of_eq_nsmul 2 e2
      rwa [addOrderOf_neg] at h
    have hord : 10 ≤ addOrderOf (x+y) := by rcases hmax with h | h <;> omega
    have hcap : Cap3 (graphMagnitudeNorm admissible_completeKernel he0 he1) (-x) y 0 :=
      (cap3_sparse he0 he1 (-x) (x+y) hord).of_eq rfl (by ring)
        (by rw [three_nsmul_eq_mul]; linear_combination -r5)
    exact complete_cap_swap01 he0 he1 (complete_cap_swap12 he0 he1 hcap)
  by_cases r6 : 3*x+2*y = 0
  · have e1 : y = 3 • (x+y) := by rw [three_nsmul_eq_mul]; linear_combination -r6
    have e2 : -x = 2 • (x+y) := by rw [two_nsmul_eq_mul]; linear_combination -r6
    have hle1 : addOrderOf y ≤ addOrderOf (x+y) := addOrderOf_le_of_eq_nsmul 3 e1
    have hle2 : addOrderOf x ≤ addOrderOf (x+y) := by
      have h := addOrderOf_le_of_eq_nsmul 2 e2
      rwa [addOrderOf_neg] at h
    have hord : 10 ≤ addOrderOf (-(x+y)) := by
      rw [addOrderOf_neg]
      rcases hmax with h | h <;> omega
    have hcap : Cap3 (graphMagnitudeNorm admissible_completeKernel he0 he1) y (-x) 0 :=
      (cap3_sparse he0 he1 y (-(x+y)) hord).of_eq rfl (by ring)
        (by rw [three_nsmul_eq_mul]; linear_combination r6)
    exact complete_cap_swap01 he0 he1
      (complete_cap_swap12 he0 he1 (complete_cap_swap01 he0 he1 hcap))
  · obtain ⟨hu1,hu2,hu3⟩ := small_multiples_ne (-x) (by rw [addOrderOf_neg]; exact hx)
    obtain ⟨hv1,hv2,hv3⟩ := small_multiples_ne y hy
    obtain ⟨hw1,hw2,hw3⟩ := small_multiples_ne (-x-y)
      (by rw [← neg_add',addOrderOf_neg]; exact hs)
    have hfree : RelationFree (-x) y :=
      relationFree_of_ne (-x) y hu1 hu2 hu3 hv1 hv2 hv3 hw1 hw2 hw3
        (fun h => hF (by linear_combination -h))
        (fun h => r1 (by linear_combination -h))
        (fun h => r2 (by linear_combination h))
        (fun h => hG (by linear_combination -h))
        (fun h => hH (by linear_combination -h))
        (fun h => r3 (by linear_combination -h))
        (fun h => r4 (by linear_combination -h))
        (fun h => r5 (by linear_combination -h))
        (fun h => r6 (by linear_combination -h))
    exact (cap3_relationFree hrf he0 he1 0 (-x) y hfree).of_eq rfl (zero_add _).symm
      (zero_add _).symm

end
end Erdos513.ResidueClass
