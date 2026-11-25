/-
The powered curvature products as ordered lists of repeated cyclic factors.
This supplies the actual finite products to ProductAverages, including repeated
shifts when the period is smaller than the product window.

The mathematical products are from Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1, Section12. New formalization prepared with AI assistance.
-/
import Erdos513.ProductAverages
import Erdos513.CurvatureProfiles

namespace Erdos513.CyclicProducts

open ProductExpansion ProductAverages
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def weightedPermutations (n : ℕ) (τ : ℕ → ι ≃ ι) : List (ι ≃ ι) :=
  (List.range n).flatMap (fun r => List.replicate (n-r) (τ r))

noncomputable def weightedProduct (a : ι → ℂ) (τ : ℕ → ι ≃ ι) (n : ℕ) (k : ι) : ℂ :=
  ∏ r ∈ Finset.range n, a (τ r k)^(n-r)

noncomputable def weightedLinear (w : ℂ) (v : ι → ℂ) (τ : ℕ → ι ≃ ι) (n : ℕ) (k : ι) : ℂ :=
  linear (factorsAt (permutedFactors w v (weightedPermutations n τ)) k)

noncomputable def weightedQuadratic (w : ℂ) (v : ι → ℂ) (τ : ℕ → ι ≃ ι) (n : ℕ) (k : ι) : ℂ :=
  quadratic (factorsAt (permutedFactors w v (weightedPermutations n τ)) k)

noncomputable def weightedRemainder (w : ℂ) (v : ι → ℂ) (τ : ℕ → ι ≃ ι) (n r : ℕ) : ι → ℂ :=
  remainderFamily (permutedFactors w v (weightedPermutations n τ)) r

theorem weightedPermutations_length (n : ℕ) (τ : ℕ → ι ≃ ι) :
    (weightedPermutations n τ).length = Theta.triangular n := by
  simp only [weightedPermutations,List.length_flatMap,List.length_replicate]
  rw [← List.sum_toFinset (fun r => n-r) List.nodup_range,List.toFinset_range]
  exact CurvatureProfiles.sum_weights n

theorem prod_flatMap {α : Type*} (xs : List α) (f : α → List ℂ) :
    (xs.flatMap f).prod = (xs.map (fun a => (f a).prod)).prod := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

theorem full_weighted (w : ℂ) (v : ι → ℂ) (τ : ℕ → ι ≃ ι) (n : ℕ) (k : ι) :
    full (factorsAt (permutedFactors w v (weightedPermutations n τ)) k) =
      weightedProduct (fun i => w+v i) τ n k := by
  simp only [full,factorsAt,permutedFactors,weightedPermutations,List.map_map,
    Function.comp_def,List.map_flatMap,List.map_replicate]
  rw [prod_flatMap]
  simp only [List.prod_replicate]
  rw [← List.prod_toFinset (fun r => (w+v (τ r k))^(n-r)) List.nodup_range,
    List.toFinset_range]
  rfl

theorem base_permuted (w : ℂ) (v : ι → ℂ) (σs : List (ι ≃ ι)) (k : ι) :
    base (factorsAt (permutedFactors w v σs) k) = w^σs.length := by
  induction σs with
  | nil => simp [base,factorsAt,permutedFactors]
  | cons σ σs ih =>
      simp only [permutedFactors,List.map_cons,factorsAt,List.map_cons,
        base,List.map_cons,List.prod_cons,List.length_cons] at ih ⊢
      rw [ih,pow_succ]
      ring

theorem base_weighted (w : ℂ) (v : ι → ℂ) (τ : ℕ → ι ≃ ι) (n : ℕ) (k : ι) :
    base (factorsAt (permutedFactors w v (weightedPermutations n τ)) k) =
      w^Theta.triangular n := by
  rw [base_permuted,weightedPermutations_length]

theorem weightedRemainder_one (w : ℂ) (v : ι → ℂ) (τ : ℕ → ι ≃ ι) (n : ℕ) (k : ι) :
    weightedRemainder w v τ n 1 k =
      weightedProduct (fun i => w+v i) τ n k - w^Theta.triangular n := by
  unfold weightedRemainder remainderFamily
  rw [remainder_one,full_weighted,base_weighted]

theorem weightedRemainder_two (w : ℂ) (v : ι → ℂ) (τ : ℕ → ι ≃ ι) (n : ℕ) (k : ι) :
    weightedRemainder w v τ n 2 k = weightedProduct (fun i => w+v i) τ n k -
      w^Theta.triangular n - weightedLinear w v τ n k := by
  unfold weightedRemainder remainderFamily
  rw [remainder_two,full_weighted,base_weighted]
  rfl

theorem weightedRemainder_three (w : ℂ) (v : ι → ℂ) (τ : ℕ → ι ≃ ι) (n : ℕ) (k : ι) :
    weightedRemainder w v τ n 3 k = weightedProduct (fun i => w+v i) τ n k -
      w^Theta.triangular n - weightedLinear w v τ n k - weightedQuadratic w v τ n k := by
  unfold weightedRemainder remainderFamily
  rw [remainder_three,full_weighted,base_weighted]
  rfl

theorem norm_weightedRemainder_le {w : ℂ} {v : ι → ℂ} {R e : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e) (hw : ‖w‖ ≤ R)
    (hfull : ∀ i, ‖w+v i‖ ≤ R) (hv : ∀ i, ‖v i‖ ≤ e)
    (τ : ℕ → ι ≃ ι) (n r : ℕ) (k : ι) :
    ‖weightedRemainder w v τ n r k‖ ≤ weight R (Theta.triangular n) r*e^r := by
  have hb := permutedFactors_bounds hw hfull hv (weightedPermutations n τ)
  have h := norm_remainder_le hR he (hb.1 k) r
  simpa only [weightedRemainder,remainderFamily,factorsAt,permutedFactors,
    List.length_map,weightedPermutations_length] using h

theorem rms_weightedRemainder_le {w : ℂ} {v : ι → ℂ} {R e : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e) (hw : ‖w‖ ≤ R)
    (hfull : ∀ i, ‖w+v i‖ ≤ R) (hv : ∀ i, ‖v i‖ ≤ e)
    (τ : ℕ → ι ≃ ι) (n r : ℕ) :
    rms (weightedRemainder w v τ n (r+1)) ≤ weight R (Theta.triangular n) (r+1)*e^r*rms v := by
  simpa only [weightedRemainder,weightedPermutations_length] using
    rms_permuted_remainder_le hR he hw hfull hv (weightedPermutations n τ) r

theorem meanNorm_weightedRemainder_le {w : ℂ} {v : ι → ℂ} {R e : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e) (hw : ‖w‖ ≤ R)
    (hfull : ∀ i, ‖w+v i‖ ≤ R) (hv : ∀ i, ‖v i‖ ≤ e)
    (τ : ℕ → ι ≃ ι) (n r : ℕ) :
    meanNorm (weightedRemainder w v τ n (r+2)) ≤
      weight R (Theta.triangular n) (r+2)*e^r*(rms v)^2 := by
  simpa only [weightedRemainder,weightedPermutations_length] using
    meanNorm_permuted_remainder_le hR he hw hfull hv (weightedPermutations n τ) r

end Erdos513.CyclicProducts
