/-
Real algebra for the two-edge cyclic estimate of Section 8.1 (order two: the
quintic `1-t-2t²+53t³+64t⁴+20t⁵ ≥ 0` in homogeneous form and the resulting
Jensen loss; order three: the tangent loss).
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 8.1. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). New formalization prepared with AI assistance.
-/
import Erdos513.CyclicLoss

namespace Erdos513.CyclicTwoEdgeAlgebra

/-- Homogeneous form of `1-t-2t²+53t³+64t⁴+20t⁵ ≥ 0` for `t ≥ 0` (`t=J/X`). -/
theorem quintic_nonneg {X J : ℝ} (hX : 0 ≤ X) (hJ : 0 ≤ J) :
    0 ≤ X^5-X^4*J-2*X^3*J^2+53*X^2*J^3+64*X*J^4+20*J^5 := by
  by_cases h : 2*J ≤ X
  · have h1 : 0 ≤ X-2*J := by linarith
    have e : X^5-X^4*J-2*X^3*J^2+53*X^2*J^3+64*X*J^4+20*J^5 =
        X^3*((X-2*J)*(X+J))+53*X^2*J^3+64*X*J^4+20*J^5 := by ring
    rw [e]
    positivity
  · have h1 : 0 ≤ 2*J-X := by linarith
    have e : X^5-X^4*J-2*X^3*J^2+53*X^2*J^3+64*X*J^4+20*J^5 =
        X^5+X^2*J*((2*J-X)*(X+4*J)+45*J^2)+64*X*J^4+20*J^5 := by ring
    rw [e]
    positivity

/-- The polynomial form of `(2+3t/D)² ≤ 5(1+t)` with `A(1+2t) ≤ 1`. -/
theorem order_two_core {A X J : ℝ} (hA0 : 0 ≤ A) (hX : 0 ≤ X) (hJ0 : 0 ≤ J)
    (hK : A*(X+2*J) ≤ X) : X*(2*(X+J)+3*A*J)^2 ≤ 5*(X+J)^3 := by
  have hW : 0 ≤ X+2*J := by linarith
  have h1 : (2*(X+J)+3*A*J)*(X+2*J) ≤ 2*(X+J)*(X+2*J)+3*J*X := by
    nlinarith [mul_le_mul_of_nonneg_left hK (show 0 ≤ 3*J by linarith)]
  have h0 : 0 ≤ (2*(X+J)+3*A*J)*(X+2*J) := by positivity
  have h2 : ((2*(X+J)+3*A*J)*(X+2*J))^2 ≤ (2*(X+J)*(X+2*J)+3*J*X)^2 :=
    pow_le_pow_left₀ h0 h1 2
  have h3 : X*(2*(X+J)*(X+2*J)+3*J*X)^2 ≤ 5*(X+J)^3*(X+2*J)^2 := by
    have hq := quintic_nonneg hX hJ0
    have e : 5*(X+J)^3*(X+2*J)^2-X*(2*(X+J)*(X+2*J)+3*J*X)^2 =
        X^5-X^4*J-2*X^3*J^2+53*X^2*J^3+64*X*J^4+20*J^5 := by ring
    linarith
  rcases hW.eq_or_lt with hW0 | hWpos
  · have hX0 : X = 0 := by linarith
    have hJ00 : J = 0 := by linarith
    rw [hX0, hJ00]
    norm_num
  · have hW2 : 0 < (X+2*J)^2 := pow_pos hWpos 2
    refine le_of_mul_le_mul_right ?_ hW2
    calc X*(2*(X+J)+3*A*J)^2*(X+2*J)^2 = X*((2*(X+J)+3*A*J)*(X+2*J))^2 := by ring
      _ ≤ X*(2*(X+J)*(X+2*J)+3*J*X)^2 := mul_le_mul_of_nonneg_left h2 hX
      _ ≤ 5*(X+J)^3*(X+2*J)^2 := h3

/-- `√(1+x) ≤ 1+x/2` turned into a lower bound for the loss factor `H`. -/
theorem lossFactor_lower {x L v : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L) (h : L*(4+x)^2 ≤ 2*v) :
    L ≤ v*CyclicLoss.lossFactor x := by
  have hs0 : 0 ≤ Real.sqrt (1+x) := Real.sqrt_nonneg _
  have hs : Real.sqrt (1+x) ≤ 1+x/2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg x]⟩
  have h1 : (1+Real.sqrt (1+x))^2 ≤ (2+x/2)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 3+x/2+Real.sqrt (1+x) by linarith)]
  have h3 := mul_le_mul_of_nonneg_left h1 hL
  unfold CyclicLoss.lossFactor
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  nlinarith [h3, h]

/-- Order two: Jensen with `v₂=2A(1-A)+J`, `m₃=6AJ`, `0 ≤ J ≤ (1-A)²` gives the
loss `A(1-A)/5`, including the degenerate cases `A=0,1`. -/
theorem order_two_loss {A J : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hJ0 : 0 ≤ J)
    (hJ : J ≤ (1-A)^2) :
    A*(1-A)/5 ≤ (2*(A*(1-A))+J)*CyclicLoss.lossFactor (6*A*J/(2*(A*(1-A))+J)) := by
  have hE : 0 ≤ A*(1-A) := mul_nonneg hA0 (by linarith)
  have hcore : 2*(A*(1-A))*(2*(2*(A*(1-A))+J)+3*A*J)^2 ≤ 5*(2*(A*(1-A))+J)^3 :=
    order_two_core hA0 (mul_nonneg zero_le_two hE) hJ0
      (by nlinarith [mul_le_mul_of_nonneg_left hJ hA0])
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 2*(A*(1-A))+J := ⟨_, rfl⟩
  rw [← hv] at hcore ⊢
  have hv0 : 0 ≤ v := by rw [hv]; linarith
  rcases hv0.eq_or_lt with h0 | hpos
  · have hE0 : A*(1-A) = 0 := by linarith
    rw [← h0, hE0]
    norm_num
  · have hy : 6*A*J/v*v = 6*A*J := div_mul_cancel₀ _ hpos.ne'
    obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = 6*A*J/v := ⟨_, rfl⟩
    rw [← hydef] at hy ⊢
    have hy0 : 0 ≤ y := by rw [hydef]; positivity
    apply lossFactor_lower hy0 (div_nonneg hE (by norm_num))
    have h4 : A*(1-A)/5*(4+y)^2*v^2 ≤ 2*v*v^2 := by
      have e : A*(1-A)/5*(4+y)^2*v^2 = A*(1-A)/5*(4*v+y*v)^2 := by ring
      rw [e, hy]
      nlinarith [hcore]
    exact le_of_mul_le_mul_right h4 (pow_pos hpos 2)

/-- Order three: the tangent loss minus the claimed loss is
`A(1-A)/20+BC(3-11A)/16 ≥ 0`. -/
theorem order_three_loss {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hS : A+B+C = 1) :
    A*(B+C)/5 ≤ (A*(B+C)+B*C)/4-(12*A*B*C+(B+C)*(B*C))/16 := by
  have hBC : B+C = 1-A := by linarith
  have hA1 : A ≤ 1 := by linarith
  have e : (A*(B+C)+B*C)/4-(12*A*B*C+(B+C)*(B*C))/16-A*(B+C)/5 =
      A*(1-A)/20+B*C*(3-11*A)/16 := by rw [hBC]; ring
  have hBC0 : 0 ≤ B*C := mul_nonneg hB hC
  have hmain : 0 ≤ A*(1-A)/20+B*C*(3-11*A)/16 := by
    by_cases h : 11*A ≤ 3
    · have h1 : 0 ≤ A*(1-A) := mul_nonneg hA (by linarith)
      have h2 : 0 ≤ B*C*(3-11*A) := mul_nonneg hBC0 (by linarith)
      linarith
    · have h3 : 0 ≤ 11*A-3 := by linarith
      have h4 : 4*(B*C) ≤ (1-A)^2 := by rw [← hBC]; nlinarith [sq_nonneg (B-C)]
      have h5 := mul_le_mul_of_nonneg_right h4 h3
      have h6 : 0 ≤ 55*A^2-54*A+15 := by nlinarith [sq_nonneg (A-27/55)]
      nlinarith [h5, mul_nonneg (sub_nonneg.mpr hA1) h6]
  linarith

end Erdos513.CyclicTwoEdgeAlgebra
