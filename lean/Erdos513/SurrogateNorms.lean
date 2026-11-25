/-
Public interface for all Section 8 surrogate norm properties. Source formulas:
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1. Proof implementation,
including the positive polynomial proof for the extra two-component norm,
prepared with AI assistance. No external numerical or convexity oracle is used.
-/
import Erdos513.SurrogateNormsAPConvex
import Erdos513.SurrogateNormsExtraConvex

namespace Erdos513.SurrogateNorms

open Set
open scoped BigOperators Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def completeKernel (i j : ι) : ℝ := if i=j then 0 else 1

theorem admissible_completeKernel : admissible (completeKernel (ι:=ι)) := by
  intro i j
  unfold completeKernel
  split_ifs <;> norm_num

def starKernel (i j : Fin 3) : ℝ := if i≠j ∧ (i=0 ∨ j=0) then 1 else 0

theorem admissible_starKernel : admissible starKernel := by
  intro i j
  unfold starKernel
  split_ifs <;> norm_num

theorem completeKernel_quartic_two (x : Fin 2 → ℝ) :
    quartic completeKernel x=x 0^2*x 1^2 := by
  simp [quartic,completeKernel,Fin.sum_univ_two]
  ring

theorem completeKernel_quartic_three (x : Fin 3 → ℝ) :
    quartic completeKernel x=x 0^2*x 1^2+x 0^2*x 2^2+x 1^2*x 2^2 := by
  simp [quartic,completeKernel,Fin.sum_univ_succ]
  ring

theorem starKernel_quartic_three (x : Fin 3 → ℝ) :
    quartic starKernel x=x 0^2*x 1^2+x 0^2*x 2^2 := by
  simp [quartic,starKernel,Fin.sum_univ_succ]
  ring

theorem completeGraph_two_formula (eta : ℝ) (z : Fin 2 → ℂ) :
    complexSurrogate completeKernel eta z=euclidean z-
      eta*(‖z 0‖^2*‖z 1‖^2)/(euclidean z)^3 := by
  simp only [complexSurrogate,surrogate,completeKernel_quartic_two,euclidean,energy]

theorem completeGraph_three_formula (eta : ℝ) (z : Fin 3 → ℂ) :
    complexSurrogate completeKernel eta z=euclidean z-
      eta*(‖z 0‖^2*‖z 1‖^2+‖z 0‖^2*‖z 2‖^2+‖z 1‖^2*‖z 2‖^2)/(euclidean z)^3 := by
  simp only [complexSurrogate,surrogate,completeKernel_quartic_three,euclidean,energy]

theorem starGraph_three_formula (eta : ℝ) (z : Fin 3 → ℂ) :
    complexSurrogate starKernel eta z=euclidean z-
      eta*(‖z 0‖^2*‖z 1‖^2+‖z 0‖^2*‖z 2‖^2)/(euclidean z)^3 := by
  simp only [complexSurrogate,surrogate,starKernel_quartic_three,euclidean,energy]

/-- Every graph choice and rational graph weight used in the source is within
the proven parameter range. -/
theorem source_graph_weights :
    (0:ℝ) ≤ 1/5 ∧ (1/5:ℝ) ≤ 1/4 ∧ (0:ℝ) ≤ 21/125 ∧ (21/125:ℝ) ≤ 1/4 := by norm_num

/-- All exact norm properties for the AP expression in one endpoint. -/
theorem ap_norm_properties :
    (∀ z : Fin 3 → ℂ, 0 ≤ complexAP z) ∧
    (∀ z : Fin 3 → ℂ, complexAP z=0 ↔ z=0) ∧
    (∀ z w : Fin 3 → ℂ, complexAP (z+w) ≤ complexAP z+complexAP w) ∧
    (∀ c : ℂ, ∀ z : Fin 3 → ℂ, complexAP (c • z)=‖c‖*complexAP z) ∧
    ConvexOn ℝ Set.univ complexAP ∧
    (∀ z w : Fin 3 → ℂ, |complexAP z-complexAP w| ≤ euclidean (z-w)) :=
  ⟨apMagnitudeNorm.complex_nonneg,complexAP_eq_zero_iff,complexAP_add_le,
    complexAP_smul,convexOn_complexAP,abs_complexAP_sub_le_euclidean⟩

/-- All exact norm properties for the eta=1/4,zeta=15/64 extra expression. -/
theorem extra_norm_properties :
    (∀ z : Fin 2 → ℂ, 0 ≤ complexExtra z) ∧
    (∀ z : Fin 2 → ℂ, complexExtra z=0 ↔ z=0) ∧
    (∀ z w : Fin 2 → ℂ, complexExtra (z+w) ≤ complexExtra z+complexExtra w) ∧
    (∀ c : ℂ, ∀ z : Fin 2 → ℂ, complexExtra (c • z)=‖c‖*complexExtra z) ∧
    ConvexOn ℝ Set.univ complexExtra ∧
    (∀ z w : Fin 2 → ℂ, |complexExtra z-complexExtra w| ≤ euclidean (z-w)) :=
  ⟨extraMagnitudeNorm.complex_nonneg,complexExtra_eq_zero_iff,complexExtra_add_le,
    complexExtra_smul,convexOn_complexExtra,abs_complexExtra_sub_le_euclidean⟩

end
end Erdos513.SurrogateNorms
