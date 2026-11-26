/-
The two-edge estimate of Section 8.1, order three, on a finite probability
space: `δ³=1` with vanishing first and second moments, `v₂=2(A(B+C)+BC)`,
`m₃=12ABC+2Re(c³) ≤ 12ABC+(B+C)BC`, and the tangent bound give the loss
`A(B+C)/5`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 8.1. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). New formalization prepared with AI assistance.
-/
import Erdos513.CyclicTwoEdgeAlgebra
import Erdos513.CyclicTwoEdgeMoments

namespace Erdos513.CyclicTwoEdgeOrderThree

open Complex
local notation "cj" => (starRingEnd ℂ)

theorem re_mul_re (u v : ℂ) : 2*u.re*(2*v.re) = 2*(u*v).re+2*(u*cj v).re := by
  simp only [mul_re, conj_re, conj_im]
  ring

theorem order_three_square (a b c y : ℂ) (hy : normSq y = 1) :
    2*normSq (a+b*y)+(2*(c*y).re)^2 =
      2*(normSq a+normSq b)+2*normSq c+4*(cj a*b*y).re+2*((c*y)^2).re := by
  have h2 := CyclicMoments.realPart_moment_two (c*y)
  rw [normSq_mul, hy, mul_one] at h2
  rw [CyclicMoments.normSq_two_term a b y hy]
  linear_combination h2

theorem order_three_cube (a b c y : ℂ) (hy : normSq y = 1) (hy3 : y^3 = 1) :
    6*(2*(c*y).re*normSq (a+b*y))+(2*(c*y).re)^3 =
      12*(c*cj (cj a*b)).re+2*(c^3).re+(12*(normSq a+normSq b)+6*normSq c)*(c*y).re
        +12*(c*(cj a*b)*y^2).re := by
  have h3 := CyclicMoments.realPart_moment_three (c*y)
  rw [mul_pow c y 3, hy3, mul_one, normSq_mul, hy, mul_one] at h3
  have hp := re_mul_re (c*y) (cj a*b*y)
  have e1 : c*y*(cj a*b*y) = c*(cj a*b)*y^2 := by ring
  have e2 : c*y*cj (cj a*b*y) = c*cj (cj a*b) := by
    rw [map_mul (starRingEnd ℂ) (cj a*b) y, mul_mul_mul_comm, Complex.mul_conj, hy, ofReal_one,
      mul_one]
  rw [e1, e2] at hp
  rw [CyclicMoments.normSq_two_term a b y hy]
  linear_combination h3+6*hp

section Weighted

variable {ι : Type*} [Fintype ι]

/-- Normalised two-edge bound, order three. -/
theorem weighted_order_three (w : ι → ℝ) (φ ψ : ι → ℂ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hφ : ∀ i, normSq (φ i) = 1) (hψ : ∀ i, normSq (ψ i) = 1)
    (hψ3 : ∀ i, (ψ i)^3 = 1)
    (hψm : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∑ i, (w i:ℂ)*(ψ i)^k = 0)
    (hV : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ F : ℂ → ℂ, ∑ i, (w i:ℂ)*(F (ψ i)*(φ i)^k) = 0)
    (p q t : ℂ) (hS : normSq p+normSq q+normSq t = 1) :
    (∑ i, w i*‖p+(q+t*ψ i)*φ i‖) ≤
      1-(1/5:ℝ)*(normSq p*normSq q+normSq p*normSq t) := by
  let a := cj p*q
  let b := cj p*t
  let c := cj q*t
  let z : ι → ℝ := fun i => 2*((a+b*ψ i)*φ i).re+2*(c*ψ i).re
  have hzsq (i : ι) : 1+z i = normSq (p+(q+t*ψ i)*φ i) := by
    rw [CyclicTwoEdgeMoments.normSq_two_edge p q t (φ i) (ψ i) (hφ i) (hψ i), hS]
  have hz (i : ι) : -1 ≤ z i := by
    have h := normSq_nonneg (p+(q+t*ψ i)*φ i)
    rw [← hzsq] at h
    linarith
  have hsqrt (i : ι) : Real.sqrt (1+z i) = ‖p+(q+t*ψ i)*φ i‖ := by
    rw [hzsq]
    exact (Complex.norm_def _).symm
  obtain ⟨h1, h2, h3⟩ := CyclicTwoEdgeMoments.weighted_two_edge_moments w φ ψ a b c hφ hV
  have hd1 (d : ℂ) : ∑ i, w i*(d*ψ i).re = 0 := by
    simpa only [pow_one] using
      CyclicMoments.weighted_re_power_eq_zero w ψ d 1 (hψm 1 le_rfl (by norm_num))
  have hd2 (d : ℂ) : ∑ i, w i*(d*(ψ i)^2).re = 0 := by
    have h := CyclicMoments.weighted_re_power_eq_zero w (fun i => (ψ i)^2) d 1
      (by simpa only [pow_one] using hψm 2 (by norm_num) le_rfl)
    simpa only [pow_one] using h
  have hd2' : ∑ i, w i*((c*ψ i)^2).re = 0 :=
    CyclicMoments.weighted_re_power_eq_zero w ψ c 2 (hψm 2 (by norm_num) le_rfl)
  have hlin (d : ℝ) (f : ι → ℝ) : (∑ i, w i*(d*f i)) = d*∑ i, w i*f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hmean : ∑ i, w i*z i = 0 := by
    change (∑ i, w i*(2*((a+b*ψ i)*φ i).re+2*(c*ψ i).re)) = 0
    rw [h1]
    calc (∑ i, w i*(2*(c*ψ i).re)) = 2*∑ i, w i*(c*ψ i).re := hlin 2 (fun i => (c*ψ i).re)
      _ = 0 := by rw [hd1, mul_zero]
  have hv2 : ∑ i, w i*(z i)^2 = 2*(normSq a+normSq b)+2*normSq c := by
    change (∑ i, w i*(2*((a+b*ψ i)*φ i).re+2*(c*ψ i).re)^2) = _
    rw [h2]
    have e (i : ι) : w i*(2*normSq (a+b*ψ i)+(2*(c*ψ i).re)^2) =
        (2*(normSq a+normSq b)+2*normSq c)*w i+4*(w i*(cj a*b*ψ i).re)
          +2*(w i*((c*ψ i)^2).re) := by
      rw [order_three_square a b c (ψ i) (hψ i)]
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hd1, hd2', mul_one, mul_zero,
      add_zero]
  have hm3 : ∑ i, w i*(z i)^3 = 12*(c*cj (cj a*b)).re+2*(c^3).re := by
    change (∑ i, w i*(2*((a+b*ψ i)*φ i).re+2*(c*ψ i).re)^3) = _
    rw [h3]
    have e (i : ι) : w i*(6*(2*(c*ψ i).re*normSq (a+b*ψ i))+(2*(c*ψ i).re)^3) =
        (12*(c*cj (cj a*b)).re+2*(c^3).re)*w i
          +(12*(normSq a+normSq b)+6*normSq c)*(w i*(c*ψ i).re)
          +12*(w i*(c*(cj a*b)*(ψ i)^2).re) := by
      rw [order_three_cube a b c (ψ i) (hψ i) (hψ3 i)]
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hd1, hd2, mul_one, mul_zero,
      add_zero]
  have hA0 : 0 ≤ normSq p := normSq_nonneg p
  have hB0 : 0 ≤ normSq q := normSq_nonneg q
  have hC0 : 0 ≤ normSq t := normSq_nonneg t
  have hna : normSq a+normSq b = normSq p*(normSq q+normSq t) := by
    simp only [a, b, normSq_mul, normSq_conj]
    ring
  have hnc : normSq c = normSq q*normSq t := by simp only [c, normSq_mul, normSq_conj]
  have htri : (c*cj (cj a*b)).re = normSq p*normSq q*normSq t := by
    simp only [a, b, c, normSq_apply, mul_re, mul_im, conj_re, conj_im]
    ring
  have hc3 : 2*(c^3).re ≤ (normSq q+normSq t)*(normSq q*normSq t) := by
    have h := Complex.re_le_norm (c^3)
    have hn : ‖c^3‖ = (‖q‖*‖t‖)^3 := by
      simp only [c, norm_pow, norm_mul, norm_conj]
    rw [hn] at h
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [mul_nonneg (sq_nonneg (‖q‖-‖t‖)) (mul_nonneg (sq_nonneg ‖q‖) (sq_nonneg ‖t‖))]
  have hcub := CyclicLoss.weighted_cubic_loss w z hw hw1 hz hmean
  rw [hv2, hm3, hna, hnc, htri] at hcub
  simp only [hsqrt] at hcub
  have hmain := CyclicTwoEdgeAlgebra.order_three_loss hA0 hB0 hC0 hS
  linarith

end Weighted

end Erdos513.CyclicTwoEdgeOrderThree
