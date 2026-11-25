/-
Identification of the first ordered-product coefficient with the weighted
linear curvature expression used in Section12 of the source paper.
-/
import Erdos513.CyclicProducts

namespace Erdos513.CyclicProducts

open ProductExpansion ProductAverages
open scoped BigOperators

theorem base_const_list (w : ℂ) (bs : List ℂ) :
    base (bs.map (fun b => (w,b))) = w^bs.length := by
  induction bs with
  | nil => simp [base]
  | cons b bs ih =>
      simp only [List.map_cons,base,List.map_cons,List.prod_cons,List.length_cons] at ih ⊢
      rw [ih,pow_succ]
      ring

theorem linear_const_list (w : ℂ) (bs : List ℂ) :
    linear (bs.map (fun b => (w,b))) = w^(bs.length-1)*bs.sum := by
  induction bs with
  | nil => simp [linear]
  | cons b bs ih =>
      cases bs with
      | nil => simp [linear,base]
      | cons c cs =>
          change w*linear ((c::cs).map (fun b => (w,b))) +
            b*base ((c::cs).map (fun b => (w,b))) = _
          rw [ih,base_const_list]
          simp only [List.length_cons,List.sum_cons,Nat.add_sub_cancel]
          simp only [pow_succ]
          ring

theorem sum_flatMap {α : Type*} (xs : List α) (f : α → List ℂ) :
    (xs.flatMap f).sum = (xs.map (fun a => (f a).sum)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem linear_permuted (w : ℂ) (v : ι → ℂ) (σs : List (ι ≃ ι)) (k : ι) :
    linear (factorsAt (permutedFactors w v σs) k) =
      w^(σs.length-1)*(σs.map (fun σ => v (σ k))).sum := by
  have heq : factorsAt (permutedFactors w v σs) k =
      (σs.map (fun σ => v (σ k))).map (fun b => (w,b)) := by
    simp [factorsAt,permutedFactors,List.map_map]
  rw [heq,linear_const_list,List.length_map]

theorem sum_weighted_permutations (v : ι → ℂ) (τ : ℕ → ι ≃ ι) (n : ℕ) (k : ι) :
    ((weightedPermutations n τ).map (fun σ => v (σ k))).sum =
      ∑ r ∈ Finset.range n, (n-r : ℕ)*v (τ r k) := by
  simp only [weightedPermutations,List.map_flatMap,List.map_replicate]
  rw [sum_flatMap]
  simp only [List.sum_replicate,nsmul_eq_mul]
  rw [← List.sum_toFinset (fun r => (n-r : ℕ)*v (τ r k)) List.nodup_range,
    List.toFinset_range]

/-- The actual first-degree product term is the explicit weighted sum used in
the Fourier multiplier computation. -/
theorem weightedLinear_eq (w : ℂ) (v : ι → ℂ) (τ : ℕ → ι ≃ ι) (n : ℕ) (k : ι) :
    weightedLinear w v τ n k = w^(Theta.triangular n-1)*
      ∑ r ∈ Finset.range n, (n-r : ℕ)*v (τ r k) := by
  rw [weightedLinear,linear_permuted,weightedPermutations_length,sum_weighted_permutations]

end Erdos513.CyclicProducts
