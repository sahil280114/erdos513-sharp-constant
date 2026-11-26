/-
The two-edge estimate of Section 8.1, order two, on a finite probability
space: `δ=±1` with mean zero, `v₂=2A(1-A)+J`, `m₃=6AJ`, `J=4(Re c)²`, and the
moment-sensitive Jensen bound give the loss `A(1-A)/5`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 8.1. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). New formalization prepared with AI assistance.
-/
import Erdos513.CyclicTwoEdgeAlgebra
import Erdos513.CyclicTwoEdgeMoments

namespace Erdos513.CyclicTwoEdgeOrderTwo

open Complex
local notation "cj" => (starRingEnd ℂ)

/-- The `δ`-moments for a real sign `s`. -/
theorem order_two_pointwise (a b c : ℂ) (s : ℝ) (hs : s^2 = 1) :
    2*normSq (a+b*(s:ℂ))+(2*(c*(s:ℂ)).re)^2 =
      2*(normSq a+normSq b)+4*c.re^2+4*(cj a*b).re*s ∧
    6*(2*(c*(s:ℂ)).re*normSq (a+b*(s:ℂ)))+(2*(c*(s:ℂ)).re)^3 =
      24*c.re*(cj a*b).re+(12*c.re*(normSq a+normSq b)+8*c.re^3)*s := by
  have e1 : (c*(s:ℂ)).re = c.re*s := by
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  have e2 : normSq (a+b*(s:ℂ)) = normSq a+normSq b*s^2+2*s*(cj a*b).re := by
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, conj_re,
      conj_im, mul_zero, sub_zero, add_zero, zero_add]
    ring
  rw [e1, e2]
  constructor
  · linear_combination (2*normSq b+4*c.re^2)*hs
  · linear_combination (12*c.re*normSq b*s+24*c.re*(cj a*b).re+8*c.re^3*s)*hs

section Weighted

variable {ι : Type*} [Fintype ι]

/-- Normalised two-edge bound, order two: `δ_i = s i = ±1`. -/
theorem weighted_order_two (w : ι → ℝ) (φ : ι → ℂ) (s : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hφ : ∀ i, normSq (φ i) = 1) (hs : ∀ i, s i^2 = 1)
    (hs0 : ∑ i, w i*s i = 0)
    (hV : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ F : ℂ → ℂ,
      ∑ i, (w i:ℂ)*(F ((s i:ℝ):ℂ)*(φ i)^k) = 0)
    (p q t : ℂ) (hS : normSq p+normSq q+normSq t = 1) :
    (∑ i, w i*‖p+(q+t*((s i:ℝ):ℂ))*φ i‖) ≤
      1-(1/5:ℝ)*(normSq p*normSq q+normSq p*normSq t) := by
  have hψn (i : ι) : normSq ((s i:ℝ):ℂ) = 1 := by rw [normSq_ofReal, ← sq, hs i]
  let a := cj p*q
  let b := cj p*t
  let c := cj q*t
  let z : ι → ℝ := fun i => 2*((a+b*((s i:ℝ):ℂ))*φ i).re+2*(c*((s i:ℝ):ℂ)).re
  have hzsq (i : ι) : 1+z i = normSq (p+(q+t*((s i:ℝ):ℂ))*φ i) := by
    rw [CyclicTwoEdgeMoments.normSq_two_edge p q t (φ i) _ (hφ i) (hψn i), hS]
  have hz (i : ι) : -1 ≤ z i := by
    have h := normSq_nonneg (p+(q+t*((s i:ℝ):ℂ))*φ i)
    rw [← hzsq] at h
    linarith
  have hsqrt (i : ι) : Real.sqrt (1+z i) = ‖p+(q+t*((s i:ℝ):ℂ))*φ i‖ := by
    rw [hzsq]
    exact (Complex.norm_def _).symm
  obtain ⟨h1, h2, h3⟩ := CyclicTwoEdgeMoments.weighted_two_edge_moments w φ
    (fun i => ((s i:ℝ):ℂ)) a b c hφ hV
  have haff (α β : ℝ) : ∑ i, w i*(α+β*s i) = α := by
    have e : ∀ i, w i*(α+β*s i) = α*w i+β*(w i*s i) := fun i => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hs0, mul_one, mul_zero,
      add_zero]
  have hpt (i : ι) := order_two_pointwise a b c (s i) (hs i)
  have e1 (i : ι) : (c*((s i:ℝ):ℂ)).re = c.re*s i := by
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  have hmean : ∑ i, w i*z i = 0 := by
    change (∑ i, w i*(2*((a+b*((s i:ℝ):ℂ))*φ i).re+2*(c*((s i:ℝ):ℂ)).re)) = 0
    rw [h1]
    calc (∑ i, w i*(2*(c*((s i:ℝ):ℂ)).re)) = ∑ i, w i*(0+2*c.re*s i) :=
          Finset.sum_congr rfl (fun i _ => by rw [e1 i]; ring)
      _ = 0 := haff 0 (2*c.re)
  have hv2 : ∑ i, w i*(z i)^2 = 2*(normSq a+normSq b)+4*c.re^2 := by
    change (∑ i, w i*(2*((a+b*((s i:ℝ):ℂ))*φ i).re+2*(c*((s i:ℝ):ℂ)).re)^2) = _
    rw [h2]
    calc (∑ i, w i*(2*normSq (a+b*((s i:ℝ):ℂ))+(2*(c*((s i:ℝ):ℂ)).re)^2))
        = ∑ i, w i*((2*(normSq a+normSq b)+4*c.re^2)+4*(cj a*b).re*s i) :=
          Finset.sum_congr rfl (fun i _ => by rw [(hpt i).1])
      _ = 2*(normSq a+normSq b)+4*c.re^2 := haff _ _
  have hm3 : ∑ i, w i*(z i)^3 = 24*c.re*(cj a*b).re := by
    change (∑ i, w i*(2*((a+b*((s i:ℝ):ℂ))*φ i).re+2*(c*((s i:ℝ):ℂ)).re)^3) = _
    rw [h3]
    calc (∑ i, w i*(6*(2*(c*((s i:ℝ):ℂ)).re*normSq (a+b*((s i:ℝ):ℂ)))
          +(2*(c*((s i:ℝ):ℂ)).re)^3))
        = ∑ i, w i*(24*c.re*(cj a*b).re+(12*c.re*(normSq a+normSq b)+8*c.re^3)*s i) :=
          Finset.sum_congr rfl (fun i _ => by rw [(hpt i).2])
      _ = 24*c.re*(cj a*b).re := haff _ _
  have hA0 : 0 ≤ normSq p := normSq_nonneg p
  have hB0 : 0 ≤ normSq q := normSq_nonneg q
  have hC0 : 0 ≤ normSq t := normSq_nonneg t
  have hBC : normSq q+normSq t = 1-normSq p := by linarith
  have hna : normSq a+normSq b = normSq p*(1-normSq p) := by
    simp only [a, b, normSq_mul, normSq_conj]
    rw [← hBC]
    ring
  have hP : (cj a*b).re = normSq p*c.re := by
    simp only [a, b, c, normSq_apply, mul_re, mul_im, conj_re, conj_im]
    ring
  have hcre : c.re^2 ≤ normSq q*normSq t := by
    have h : normSq c = normSq q*normSq t := by simp only [c, normSq_mul, normSq_conj]
    rw [← h, normSq_apply]
    nlinarith [mul_self_nonneg c.im]
  have hJ : 4*c.re^2 ≤ (1-normSq p)^2 := by
    rw [← hBC]
    nlinarith [sq_nonneg (normSq q-normSq t), hcre]
  have hJen := CyclicLoss.weighted_jensen_loss w z hw hw1 hz hmean
  rw [hv2, hm3, hna, hP] at hJen
  have e : 24*c.re*(normSq p*c.re) = 6*normSq p*(4*c.re^2) := by ring
  rw [e] at hJen
  have hmain := CyclicTwoEdgeAlgebra.order_two_loss hA0 (by linarith)
    (show (0:ℝ) ≤ 4*c.re^2 by positivity) hJ
  simp only [hsqrt] at hJen
  have hAB : normSq p*normSq q+normSq p*normSq t = normSq p*(1-normSq p) := by
    rw [← hBC]
    ring
  rw [hAB]
  linarith

end Weighted

end Erdos513.CyclicTwoEdgeOrderTwo
