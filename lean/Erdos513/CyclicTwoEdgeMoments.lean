/-
Moments of the two-edge scalar test `p+(q+t*δ)*χ` of Section 8.1 on a finite
probability space: when the first three moments of `χ` vanish conditionally on
`δ`, the first three moments of the fluctuation reduce to moments in `δ` alone.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 8.1. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). New formalization prepared with AI assistance.
-/
import Erdos513.CyclicMoments

namespace Erdos513.CyclicTwoEdgeMoments

open Complex
local notation "cj" => (starRingEnd ℂ)

theorem shifted_square (β : ℂ) (D : ℝ) :
    (2*β.re+D)^2 = 2*(β^2).re+4*(D*β.re)+(2*normSq β+D^2) := by
  have h := CyclicMoments.realPart_moment_two β
  linear_combination h

theorem shifted_cube (β : ℂ) (D : ℝ) :
    (2*β.re+D)^3 = 2*(β^3).re+6*(normSq β*β.re)+6*(D*(β^2).re)+6*(D^2*β.re)
      +(6*(D*normSq β)+D^3) := by
  have h2 := CyclicMoments.realPart_moment_two β
  have h3 := CyclicMoments.realPart_moment_three β
  linear_combination h3+3*D*h2

/-- The squared two-edge test with unit `x` (first harmonic) and unit `y`. -/
theorem normSq_two_edge (p q t x y : ℂ) (hx : normSq x = 1) (hy : normSq y = 1) :
    normSq (p+(q+t*y)*x) = normSq p+normSq q+normSq t+
      (2*((cj p*q+cj p*t*y)*x).re+2*(cj q*t*y).re) := by
  rw [CyclicMoments.normSq_two_term p (q+t*y) x hx, CyclicMoments.normSq_two_term q t y hy]
  have e : cj p*(q+t*y)*x = (cj p*q+cj p*t*y)*x := by ring
  rw [e]
  ring

section Weighted

variable {ι : Type*} [Fintype ι]

/-- Conditionally on `ψ` the first three moments of `φ` vanish (`hV`); then the
moments of `2 Re((a+bψ)φ)+2 Re(cψ)` through degree three are moments in `ψ`. -/
theorem weighted_two_edge_moments (w : ι → ℝ) (φ ψ : ι → ℂ) (a b c : ℂ)
    (hφ : ∀ i, normSq (φ i) = 1)
    (hV : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ F : ℂ → ℂ, ∑ i, (w i:ℂ)*(F (ψ i)*(φ i)^k) = 0) :
    (∑ i, w i*(2*((a+b*ψ i)*φ i).re+2*(c*ψ i).re)) = ∑ i, w i*(2*(c*ψ i).re) ∧
    (∑ i, w i*(2*((a+b*ψ i)*φ i).re+2*(c*ψ i).re)^2) =
      ∑ i, w i*(2*normSq (a+b*ψ i)+(2*(c*ψ i).re)^2) ∧
    (∑ i, w i*(2*((a+b*ψ i)*φ i).re+2*(c*ψ i).re)^3) =
      ∑ i, w i*(6*(2*(c*ψ i).re*normSq (a+b*ψ i))+(2*(c*ψ i).re)^3) := by
  have hv (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (R : ℂ → ℝ) :
      ∑ i, w i*(R (ψ i)*(((a+b*ψ i)*φ i)^k).re) = 0 := by
    have h := congrArg Complex.re (hV k hk1 hk3 (fun y => ((R y:ℝ):ℂ)*(a+b*y)^k))
    rw [Complex.re_sum, Complex.zero_re] at h
    refine (Finset.sum_congr rfl ?_).trans h
    intro i _
    show w i*(R (ψ i)*(((a+b*ψ i)*φ i)^k).re) =
      ((w i:ℂ)*(((R (ψ i):ℝ):ℂ)*(a+b*ψ i)^k*(φ i)^k)).re
    rw [mul_pow, mul_assoc (((R (ψ i):ℝ):ℂ)), Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hn (i : ι) : normSq ((a+b*ψ i)*φ i) = normSq (a+b*ψ i) := by
    rw [normSq_mul, hφ i, mul_one]
  have V1 : ∑ i, w i*((a+b*ψ i)*φ i).re = 0 := by
    simpa only [pow_one, one_mul] using hv 1 le_rfl (by norm_num) (fun _ => 1)
  have V2 : ∑ i, w i*(((a+b*ψ i)*φ i)^2).re = 0 := by
    simpa only [one_mul] using hv 2 (by norm_num) (by norm_num) (fun _ => 1)
  have V3 : ∑ i, w i*(((a+b*ψ i)*φ i)^3).re = 0 := by
    simpa only [one_mul] using hv 3 (by norm_num) le_rfl (fun _ => 1)
  have V1D : ∑ i, w i*(2*(c*ψ i).re*((a+b*ψ i)*φ i).re) = 0 := by
    simpa only [pow_one] using hv 1 le_rfl (by norm_num) (fun y => 2*(c*y).re)
  have V1DD : ∑ i, w i*((2*(c*ψ i).re)^2*((a+b*ψ i)*φ i).re) = 0 := by
    simpa only [pow_one] using hv 1 le_rfl (by norm_num) (fun y => (2*(c*y).re)^2)
  have V1n : ∑ i, w i*(normSq (a+b*ψ i)*((a+b*ψ i)*φ i).re) = 0 := by
    simpa only [pow_one] using hv 1 le_rfl (by norm_num) (fun y => normSq (a+b*y))
  have V2D : ∑ i, w i*(2*(c*ψ i).re*(((a+b*ψ i)*φ i)^2).re) = 0 :=
    hv 2 (by norm_num) (by norm_num) (fun y => 2*(c*y).re)
  refine ⟨?_, ?_, ?_⟩
  · have e (i : ι) : w i*(2*((a+b*ψ i)*φ i).re+2*(c*ψ i).re) =
        2*(w i*((a+b*ψ i)*φ i).re)+w i*(2*(c*ψ i).re) := by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, V1, mul_zero, zero_add]
  · have e (i : ι) : w i*(2*((a+b*ψ i)*φ i).re+2*(c*ψ i).re)^2 =
        2*(w i*(((a+b*ψ i)*φ i)^2).re)+4*(w i*(2*(c*ψ i).re*((a+b*ψ i)*φ i).re))
          +w i*(2*normSq (a+b*ψ i)+(2*(c*ψ i).re)^2) := by
      rw [shifted_square, hn i]
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, V2, V1D, mul_zero, zero_add]
  · have e (i : ι) : w i*(2*((a+b*ψ i)*φ i).re+2*(c*ψ i).re)^3 =
        2*(w i*(((a+b*ψ i)*φ i)^3).re)+6*(w i*(normSq (a+b*ψ i)*((a+b*ψ i)*φ i).re))
          +6*(w i*(2*(c*ψ i).re*(((a+b*ψ i)*φ i)^2).re))
          +6*(w i*((2*(c*ψ i).re)^2*((a+b*ψ i)*φ i).re))
          +w i*(6*(2*(c*ψ i).re*normSq (a+b*ψ i))+(2*(c*ψ i).re)^3) := by
      rw [shifted_cube, hn i]
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, V3, V1n, V2D, V1DD, mul_zero,
      zero_add]

end Weighted

end Erdos513.CyclicTwoEdgeMoments
