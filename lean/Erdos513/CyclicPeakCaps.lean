/-
Cyclic caps on explicit residue triples and pairs for the sample norms of the
Section 9 peak models. `Cap3 F x y w` is the statement that the scalar test
`z 0 χ_x + z 1 χ_y + z 2 χ_w` on `ZMod N` has mean modulus at most `F.complex z`;
it is `SurrogateFourierDuality.CyclicCap` written on residues.
The relation-free and two-edge caps take the corresponding Section 8.1
estimates as explicit hypotheses (`CyclicPeakEstimates`).
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 8.1 and 9.2. Reused Lean foundations: Tejasvi
Singh Tomar (Apache-2.0). New formalization prepared with AI assistance.
-/
import Erdos513.CyclicPeakEstimates
import Erdos513.SurrogateFourierDuality

namespace Erdos513.CyclicPeakCaps

open Complex SurrogateNorms CyclicPeakEstimates
open scoped BigOperators

noncomputable section

variable {N : ℕ} [NeZero N]

/-- The cyclic scalar test of the residues `x,y,w` is bounded by `F`. -/
def Cap3 (F : MagnitudeNorm (Fin 3)) (x y w : ZMod N) : Prop :=
  ∀ z : Fin 3 → ℂ, (∑ j : ZMod N, (N:ℝ)⁻¹*
    ‖z 0*ZMod.stdAddChar (x*j)+z 1*ZMod.stdAddChar (y*j)+z 2*ZMod.stdAddChar (w*j)‖) ≤
      F.complex z

/-- The cyclic scalar test of the residues `x,y` is bounded by `F`. -/
def Cap2 (F : MagnitudeNorm (Fin 2)) (x y : ZMod N) : Prop :=
  ∀ z : Fin 2 → ℂ, (∑ j : ZMod N, (N:ℝ)⁻¹*
    ‖z 0*ZMod.stdAddChar (x*j)+z 1*ZMod.stdAddChar (y*j)‖) ≤ F.complex z

theorem cyclicCap_of_cap3 (F : MagnitudeNorm (Fin 3)) (r : Fin 3 → ℤ)
    (h : Cap3 F ((r 0:ℤ):ZMod N) ((r 1:ℤ):ZMod N) ((r 2:ℤ):ZMod N)) :
    SurrogateFourierDuality.CyclicCap (D:=N) F r := by
  intro z
  simpa only [SurrogateGrid.discretePolynomial,Fin.sum_univ_three] using h z

theorem cyclicCap_of_cap2 (F : MagnitudeNorm (Fin 2)) (r : Fin 2 → ℤ)
    (h : Cap2 F ((r 0:ℤ):ZMod N) ((r 1:ℤ):ZMod N)) :
    SurrogateFourierDuality.CyclicCap (D:=N) F r := by
  intro z
  simpa only [SurrogateGrid.discretePolynomial,Fin.sum_univ_two] using h z

theorem Cap3.of_eq {F : MagnitudeNorm (Fin 3)} {x y w x' y' w' : ZMod N}
    (h : Cap3 F x y w) (hx : x' = x) (hy : y' = y) (hw : w' = w) : Cap3 F x' y' w' := by
  subst hx hy hw
  exact h

theorem Cap2.of_eq {F : MagnitudeNorm (Fin 2)} {x y x' y' : ZMod N}
    (h : Cap2 F x y) (hx : x' = x) (hy : y' = y) : Cap2 F x' y' := by
  subst hx hy
  exact h

/-- Exchange of the last two coordinates, for a norm invariant under it. -/
theorem Cap3.swap12 {F : MagnitudeNorm (Fin 3)} {x y w : ZMod N}
    (hF : ∀ z : Fin 3 → ℂ, F.complex ![z 0,z 2,z 1] = F.complex z)
    (h : Cap3 F x y w) : Cap3 F x w y := by
  intro z
  have h' := h ![z 0,z 2,z 1]
  rw [hF z] at h'
  refine le_trans (le_of_eq ?_) h'
  apply Finset.sum_congr rfl
  intro j _
  change (N:ℝ)⁻¹*‖z 0*ZMod.stdAddChar (x*j)+z 1*ZMod.stdAddChar (w*j)+
      z 2*ZMod.stdAddChar (y*j)‖ =
    (N:ℝ)⁻¹*‖z 0*ZMod.stdAddChar (x*j)+z 2*ZMod.stdAddChar (y*j)+
      z 1*ZMod.stdAddChar (w*j)‖
  rw [add_right_comm]

/-- Exchange of the first two coordinates, for a norm invariant under it. -/
theorem Cap3.swap01 {F : MagnitudeNorm (Fin 3)} {x y w : ZMod N}
    (hF : ∀ z : Fin 3 → ℂ, F.complex ![z 1,z 0,z 2] = F.complex z)
    (h : Cap3 F x y w) : Cap3 F y x w := by
  intro z
  have h' := h ![z 1,z 0,z 2]
  rw [hF z] at h'
  refine le_trans (le_of_eq ?_) h'
  apply Finset.sum_congr rfl
  intro j _
  change (N:ℝ)⁻¹*‖z 0*ZMod.stdAddChar (y*j)+z 1*ZMod.stdAddChar (x*j)+
      z 2*ZMod.stdAddChar (w*j)‖ =
    (N:ℝ)⁻¹*‖z 1*ZMod.stdAddChar (x*j)+z 0*ZMod.stdAddChar (y*j)+
      z 2*ZMod.stdAddChar (w*j)‖
  rw [add_comm (z 0*ZMod.stdAddChar (y*j))]

/-! ### Coordinate symmetries of the sample norms -/

theorem euclidean_swap12 (z : Fin 3 → ℂ) : euclidean ![z 0,z 2,z 1] = euclidean z := by
  unfold euclidean
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  change Real.sqrt (‖z 0‖^2+‖z 2‖^2+‖z 1‖^2) = Real.sqrt (‖z 0‖^2+‖z 1‖^2+‖z 2‖^2)
  rw [add_right_comm]

theorem euclidean_swap01 (z : Fin 3 → ℂ) : euclidean ![z 1,z 0,z 2] = euclidean z := by
  unfold euclidean
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  change Real.sqrt (‖z 1‖^2+‖z 0‖^2+‖z 2‖^2) = Real.sqrt (‖z 0‖^2+‖z 1‖^2+‖z 2‖^2)
  rw [add_comm (‖z 1‖^2)]

theorem complete_swap12 (eta : ℝ) (z : Fin 3 → ℂ) :
    complexSurrogate completeKernel eta ![z 0,z 2,z 1] =
      complexSurrogate completeKernel eta z := by
  rw [completeGraph_three_formula,completeGraph_three_formula,euclidean_swap12]
  change euclidean z-eta*(‖z 0‖^2*‖z 2‖^2+‖z 0‖^2*‖z 1‖^2+‖z 2‖^2*‖z 1‖^2)/(euclidean z)^3 =
    euclidean z-eta*(‖z 0‖^2*‖z 1‖^2+‖z 0‖^2*‖z 2‖^2+‖z 1‖^2*‖z 2‖^2)/(euclidean z)^3
  have e : ‖z 0‖^2*‖z 2‖^2+‖z 0‖^2*‖z 1‖^2+‖z 2‖^2*‖z 1‖^2 =
      ‖z 0‖^2*‖z 1‖^2+‖z 0‖^2*‖z 2‖^2+‖z 1‖^2*‖z 2‖^2 := by ring
  rw [e]

theorem complete_swap01 (eta : ℝ) (z : Fin 3 → ℂ) :
    complexSurrogate completeKernel eta ![z 1,z 0,z 2] =
      complexSurrogate completeKernel eta z := by
  rw [completeGraph_three_formula,completeGraph_three_formula,euclidean_swap01]
  change euclidean z-eta*(‖z 1‖^2*‖z 0‖^2+‖z 1‖^2*‖z 2‖^2+‖z 0‖^2*‖z 2‖^2)/(euclidean z)^3 =
    euclidean z-eta*(‖z 0‖^2*‖z 1‖^2+‖z 0‖^2*‖z 2‖^2+‖z 1‖^2*‖z 2‖^2)/(euclidean z)^3
  have e : ‖z 1‖^2*‖z 0‖^2+‖z 1‖^2*‖z 2‖^2+‖z 0‖^2*‖z 2‖^2 =
      ‖z 0‖^2*‖z 1‖^2+‖z 0‖^2*‖z 2‖^2+‖z 1‖^2*‖z 2‖^2 := by ring
  rw [e]

theorem star_swap12 (eta : ℝ) (z : Fin 3 → ℂ) :
    complexSurrogate starKernel eta ![z 0,z 2,z 1] = complexSurrogate starKernel eta z := by
  rw [starGraph_three_formula,starGraph_three_formula,euclidean_swap12]
  change euclidean z-eta*(‖z 0‖^2*‖z 2‖^2+‖z 0‖^2*‖z 1‖^2)/(euclidean z)^3 =
    euclidean z-eta*(‖z 0‖^2*‖z 1‖^2+‖z 0‖^2*‖z 2‖^2)/(euclidean z)^3
  rw [add_comm (‖z 0‖^2*‖z 2‖^2)]

theorem ap_swap12 (z : Fin 3 → ℂ) : complexAP ![z 0,z 2,z 1] = complexAP z := by
  rw [complexAP_formula,complexAP_formula]
  change Real.sqrt (‖z 0‖^2+‖z 2‖^2+‖z 1‖^2)-
      (‖z 2‖^2*‖z 1‖^2/4+‖z 0‖^2*(‖z 2‖-‖z 1‖)^2/16)/
        (Real.sqrt (‖z 0‖^2+‖z 2‖^2+‖z 1‖^2))^3 =
    Real.sqrt (‖z 0‖^2+‖z 1‖^2+‖z 2‖^2)-
      (‖z 1‖^2*‖z 2‖^2/4+‖z 0‖^2*(‖z 1‖-‖z 2‖)^2/16)/
        (Real.sqrt (‖z 0‖^2+‖z 1‖^2+‖z 2‖^2))^3
  have e1 : ‖z 0‖^2+‖z 2‖^2+‖z 1‖^2 = ‖z 0‖^2+‖z 1‖^2+‖z 2‖^2 := by ring
  have e2 : ‖z 2‖^2*‖z 1‖^2/4+‖z 0‖^2*(‖z 2‖-‖z 1‖)^2/16 =
      ‖z 1‖^2*‖z 2‖^2/4+‖z 0‖^2*(‖z 1‖-‖z 2‖)^2/16 := by ring
  rw [e1,e2]

/-! ### Caps from the existing Section 8.1 estimates -/

/-- Euclidean cap for three pairwise distinct residues. -/
theorem cap3_euclidean (he0 : (0:ℝ) ≤ 0) (he1 : (0:ℝ) ≤ 1/4) {x y w : ZMod N}
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) :
    Cap3 (graphMagnitudeNorm admissible_completeKernel he0 he1) x y w := by
  intro z
  have hinj : Function.Injective (![x,y,w] : Fin 3 → ZMod N) := by
    intro i j
    fin_cases i <;> fin_cases j <;> first
      | (intro _; rfl)
      | (intro h; exact absurd h hxy)
      | (intro h; exact absurd h.symm hxy)
      | (intro h; exact absurd h hxw)
      | (intro h; exact absurd h.symm hxw)
      | (intro h; exact absurd h hyw)
      | (intro h; exact absurd h.symm hyw)
  have h := SurrogateCyclicCaps.euclidean_cap z (![x,y,w] : Fin 3 → ZMod N) hinj
  have hn : (graphMagnitudeNorm admissible_completeKernel he0 he1).complex z = euclidean z := by
    change complexSurrogate completeKernel 0 z = euclidean z
    rw [completeGraph_three_formula]
    ring
  rw [hn]
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro j _
  rw [SurrogateGrid.discretePolynomial,Fin.sum_univ_three]
  rfl

/-- Arithmetic-progression cap; the middle residue `s+step` is at coordinate zero. -/
theorem cap3_ap (s step : ZMod N) (hord : 7 ≤ addOrderOf step) :
    Cap3 apMagnitudeNorm (s+step) s (s+2 • step) := by
  intro z
  have h := SurrogateCyclicCaps.ap_cap s step hord z
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro j _
  rw [add_comm (z 0*ZMod.stdAddChar ((s+step)*j))]

/-- Sparse all-pairs cap on a translate of `{0,step,3 step}`. -/
theorem cap3_sparse (he0 : (0:ℝ) ≤ 21/125) (he1 : (21/125:ℝ) ≤ 1/4) (s step : ZMod N)
    (hord : 10 ≤ addOrderOf step) :
    Cap3 (graphMagnitudeNorm admissible_completeKernel he0 he1) s (s+step) (s+3 • step) := by
  intro z
  have h := SurrogateCyclicCaps.sparse_all_pairs_cap step hord z
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro j _
  rw [CyclicPeakBasic.norm_translated_three]

/-- Relation-free all-pairs cap, from the Section 8.1 estimate. -/
theorem cap3_relationFree (hest : RelationFreeEstimate) (he0 : (0:ℝ) ≤ 21/125)
    (he1 : (21/125:ℝ) ≤ 1/4) (s u v : ZMod N) (hfree : RelationFree u v) :
    Cap3 (graphMagnitudeNorm admissible_completeKernel he0 he1) s (s+u) (s+v) := by
  intro z
  have h := hest N u v hfree (z 0) (z 1) (z 2)
  have hl : (∑ j : ZMod N, (N:ℝ)⁻¹*‖z 0*ZMod.stdAddChar (s*j)+
      z 1*ZMod.stdAddChar ((s+u)*j)+z 2*ZMod.stdAddChar ((s+v)*j)‖) =
      ∑ j : ZMod N, (N:ℝ)⁻¹*‖z 0+z 1*ZMod.stdAddChar (u*j)+z 2*ZMod.stdAddChar (v*j)‖ := by
    apply Finset.sum_congr rfl
    intro j _
    rw [CyclicPeakBasic.norm_translated_three]
  rw [hl]
  change _ ≤ complexSurrogate completeKernel (21/125) z
  rw [completeGraph_three_formula]
  simpa [Complex.normSq_eq_norm_sq,euclidean,Fin.sum_univ_succ,add_assoc] using h

/-- Two-edge cap centred at the first residue, from the Section 8.1 estimate. -/
theorem cap3_star (hest : TwoEdgeEstimate) (he0 : (0:ℝ) ≤ 1/5) (he1 : (1/5:ℝ) ≤ 1/4)
    (c y w : ZMod N) (o : ℕ) (ho : o = 2 ∨ o = 3) (hδ : addOrderOf (w-y) = o)
    (hχ : 4 ≤ addOrderOf (o • (y-c))) :
    Cap3 (graphMagnitudeNorm admissible_starKernel he0 he1) c y w := by
  intro z
  have h := hest N c y w o ho hδ hχ (z 0) (z 1) (z 2)
  change _ ≤ complexSurrogate starKernel (1/5) z
  rw [starGraph_three_formula]
  simpa [Complex.normSq_eq_norm_sq,euclidean,Fin.sum_univ_succ,add_assoc] using h

/-- Euclidean cap for two distinct residues. -/
theorem cap2_euclidean (he0 : (0:ℝ) ≤ 0) (he1 : (0:ℝ) ≤ 1/4) {x y : ZMod N} (hxy : x ≠ y) :
    Cap2 (graphMagnitudeNorm admissible_completeKernel he0 he1) x y := by
  intro z
  have hinj : Function.Injective (![x,y] : Fin 2 → ZMod N) := by
    intro i j
    fin_cases i <;> fin_cases j <;> first
      | (intro _; rfl)
      | (intro h; exact absurd h hxy)
      | (intro h; exact absurd h.symm hxy)
  have h := SurrogateCyclicCaps.euclidean_cap z (![x,y] : Fin 2 → ZMod N) hinj
  have hn : (graphMagnitudeNorm admissible_completeKernel he0 he1).complex z = euclidean z := by
    change complexSurrogate completeKernel 0 z = euclidean z
    rw [completeGraph_two_formula]
    ring
  rw [hn]
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro j _
  rw [SurrogateGrid.discretePolynomial,Fin.sum_univ_two]
  rfl

/-- Two-residue cap with weight `1/5` for relative order at least three. -/
theorem cap2_fifth (he0 : (0:ℝ) ≤ 1/5) (he1 : (1/5:ℝ) ≤ 1/4) (x y : ZMod N)
    (h : 3 ≤ addOrderOf (y-x)) :
    Cap2 (graphMagnitudeNorm admissible_completeKernel he0 he1) x y :=
  fun z => SurrogateCyclicCaps.two_fifth_cap x y h z

/-- Two-residue cap with weight `1/4` for relative order at least four. -/
theorem cap2_quarter (he0 : (0:ℝ) ≤ 1/4) (he1 : (1/4:ℝ) ≤ 1/4) (x y : ZMod N)
    (h : 4 ≤ addOrderOf (y-x)) :
    Cap2 (graphMagnitudeNorm admissible_completeKernel he0 he1) x y :=
  fun z => SurrogateCyclicCaps.two_quarter_cap x y h z

end
end Erdos513.CyclicPeakCaps
