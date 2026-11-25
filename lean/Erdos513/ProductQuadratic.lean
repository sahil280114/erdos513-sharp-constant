/-
The actual quadratic product coefficient in Section12 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
The square-minus-diagonal identity avoids distinct-shift assumptions.
-/
import Erdos513.ProductCoefficients

namespace Erdos513.CyclicProducts

open ProductExpansion ProductAverages
open scoped BigOperators

/-- Exact second coefficient of a list of factors with a common base.
This includes lists of length zero or one and a vanishing base. -/
theorem quadratic_const_list (w : ℂ) (bs : List ℂ) :
    2*quadratic (bs.map (fun b => (w,b))) =
      w^(bs.length-2)*(bs.sum^2-(bs.map (fun b => b^2)).sum) := by
  induction bs with
  | nil => simp [quadratic]
  | cons b bs ih =>
      cases bs with
      | nil => simp [quadratic,linear]
      | cons c cs =>
          cases cs with
          | nil => simp [quadratic,linear,base]; ring
          | cons d ds =>
              have hp1 : (c::d::ds).length-1 = ((c::d::ds).length-2)+1 := by simp
              have hp2 : (b::c::d::ds).length-2 = ((c::d::ds).length-2)+1 := by simp
              calc
                _ = w*(2*quadratic ((c::d::ds).map (fun b => (w,b))))+
                    2*b*linear ((c::d::ds).map (fun b => (w,b))) := by
                  rw [List.map_cons,quadratic]
                  ring
                _ = w*(w^((c::d::ds).length-2)*
                      ((c::d::ds).sum^2-((c::d::ds).map (fun b => b^2)).sum))+
                    2*b*(w^((c::d::ds).length-1)*(c::d::ds).sum) := by
                  rw [ih,linear_const_list]
                _ = _ := by
                  rw [hp1,hp2,pow_succ]
                  simp only [List.sum_cons,List.map_cons]
                  ring

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem quadratic_permuted (w : ℂ) (v : ι → ℂ) (σs : List (ι ≃ ι)) (k : ι) :
    2*quadratic (factorsAt (permutedFactors w v σs) k) =
      w^(σs.length-2)*(((σs.map (fun σ => v (σ k))).sum)^2-
        (σs.map (fun σ => (v (σ k))^2)).sum) := by
  have heq : factorsAt (permutedFactors w v σs) k =
      (σs.map (fun σ => v (σ k))).map (fun b => (w,b)) := by
    simp [factorsAt,permutedFactors,List.map_map]
  rw [heq,quadratic_const_list,List.length_map,List.map_map]
  rfl

/-- The explicit weighted quadratic variation of the actual powered product.
Repeated permutations, including windows longer than a cyclic period, are
covered without any noncollision hypothesis. -/
theorem weightedQuadratic_eq_square_sub_diagonal (w : ℂ) (v : ι → ℂ)
    (τ : ℕ → ι ≃ ι) (n : ℕ) (k : ι) :
    2*weightedQuadratic w v τ n k = w^(Theta.triangular n-2)*
      ((∑ r ∈ Finset.range n, (n-r : ℕ)*v (τ r k))^2-
        ∑ r ∈ Finset.range n, (n-r : ℕ)*(v (τ r k))^2) := by
  rw [weightedQuadratic,quadratic_permuted,weightedPermutations_length,
    sum_weighted_permutations]
  rw [sum_weighted_permutations (fun j => (v j)^2)]

end Erdos513.CyclicProducts
