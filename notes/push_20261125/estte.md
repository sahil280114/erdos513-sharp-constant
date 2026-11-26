# Stream `estte` — two-edge estimate (Section 8.1, tex 397-405)

Prefix `CyclicTwoEdge`. Deliverable (statement already in `CyclicPeakEstimates.lean`, not restated):

    theorem Erdos513.CyclicTwoEdge.twoEdgeEstimate : CyclicPeakEstimates.TwoEdgeEstimate

STATUS (updated at the end of this file): see "Status log".

## Proof plan (all files under `lean/Erdos513/`)

Notation: `u=r1-r0`, `w=r2-r1` (additive order `o∈{2,3}`), `χ_j=stdAddChar (u*j)`,
`δ_j=stdAddChar (w*j)`. After removing the common character the test is
`p+(q+t*δ_j)*χ_j`. With `S=1`, `a=conj p*q`, `b=conj p*t`, `c=conj q*t`,
`g=a+b*δ`, `Δ=2 Re(c*δ)`: `Z=2 Re(g*χ)+Δ`.

1. `CyclicTwoEdgeAlgebra.lean` (real algebra only):
   - `quintic_nonneg`: `0 ≤ X^5-X^4 J-2X^3J^2+53X^2J^3+64XJ^4+20J^5` for `X,J≥0`
     (homogeneous form of the paper's `1-t-2t²+53t³+64t⁴+20t⁵≥0`).
   - `order_two_core`: `A(X+2J)≤X → X(2(X+J)+3AJ)² ≤ 5(X+J)³`.
   - `lossFactor_lower`: `L(4+x)²≤2v → L ≤ v*lossFactor x` (uses `√(1+x)≤1+x/2`).
   - `order_two_loss`: `A(1-A)/5 ≤ (2A(1-A)+J)*lossFactor (6AJ/(2A(1-A)+J))` for
     `0≤A≤1`, `0≤J≤(1-A)²`.
   - `order_three_loss`: `A(B+C)/5 ≤ (A(B+C)+BC)/4-(12ABC+(B+C)BC)/16` at `A+B+C=1`.
2. `CyclicTwoEdgeMoments.lean` (abstract finite probability space `ι`, weights `w`, unit
   phases `φ` (for χ) and arbitrary `ψ` (for δ)); hypothesis
   `hV : ∀ k, 1≤k → k≤3 → ∀ F : ℂ → ℂ, ∑ i, (w i:ℂ)*(F (ψ i)*(φ i)^k) = 0`
   ("conditionally on δ the first three moments of χ vanish"). Output, for
   `z i = 2*((a+b*ψ i)*φ i).re + 2*(c*ψ i).re`:
   `∑ w z = ∑ w Δ`, `∑ w z² = ∑ w (2|g|²+Δ²)`, `∑ w z³ = ∑ w (6Δ|g|²+Δ³)`.
3. `CyclicTwoEdgeOrderTwo.lean`: `ψ i = ±1`, `∑ w ψ = 0` ⇒ `v₂=2A(1-A)+J`, `m₃=6AJ`,
   `J=4(Re c)²≤(1-A)²`; Jensen (`CyclicLoss.weighted_jensen_loss`) + `order_two_loss`.
4. `CyclicTwoEdgeOrderThree.lean`: `ψ³=1`, `∑ w ψ=∑ w ψ²=0` ⇒ `v₂=2(A(B+C)+BC)`,
   `m₃=12ABC+2Re(c³)≤12ABC+(B+C)BC`; `CyclicLoss.weighted_cubic_loss` + `order_three_loss`.
5. `CyclicTwoEdgeShift.lean`: on `ZMod N` the shift `j ↦ j+o` fixes `δ` (as `o•w=0`) and
   multiplies `χ` by `ω=stdAddChar (o•u)` with `ω^k≠1` for `k=1,2,3`
   (`4≤addOrderOf (o•u)`), which proves `hV`; plus `∑δ=0`, `∑δ²=0` (order 3).
6. `CyclicTwoEdge.lean`: `norm_translated_three` + `homogenize_three` ⇒ `twoEdgeEstimate`.

## Status log

- 2026-11-26 07:50 CET: plan written; no Lean file built yet.
- 2026-11-26 12:37 CET: BUILT (first try), `[remote] exit=0
  log=/home/ubuntu/buildlogs/20261126-123616-35307.log lines=7`:
  `CyclicTwoEdgeAlgebra.lean`, `CyclicTwoEdgeMoments.lean`, `CyclicTwoEdgeShift.lean`.
  Signatures (namespaces `Erdos513.CyclicTwoEdgeAlgebra`, `...Moments`, `...Shift`):

      theorem quintic_nonneg {X J : ℝ} (hX : 0 ≤ X) (hJ : 0 ≤ J) :
          0 ≤ X^5-X^4*J-2*X^3*J^2+53*X^2*J^3+64*X*J^4+20*J^5
      theorem order_two_core {A X J : ℝ} (hA0 : 0 ≤ A) (hX : 0 ≤ X) (hJ0 : 0 ≤ J)
          (hK : A*(X+2*J) ≤ X) : X*(2*(X+J)+3*A*J)^2 ≤ 5*(X+J)^3
      theorem lossFactor_lower {x L v : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L) (h : L*(4+x)^2 ≤ 2*v) :
          L ≤ v*CyclicLoss.lossFactor x
      theorem order_two_loss {A J : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hJ0 : 0 ≤ J)
          (hJ : J ≤ (1-A)^2) :
          A*(1-A)/5 ≤ (2*(A*(1-A))+J)*CyclicLoss.lossFactor (6*A*J/(2*(A*(1-A))+J))
      theorem order_three_loss {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
          (hS : A+B+C = 1) :
          A*(B+C)/5 ≤ (A*(B+C)+B*C)/4-(12*A*B*C+(B+C)*(B*C))/16

      theorem normSq_two_edge (p q t x y : ℂ) (hx : normSq x = 1) (hy : normSq y = 1) :
          normSq (p+(q+t*y)*x) = normSq p+normSq q+normSq t+
            (2*((cj p*q+cj p*t*y)*x).re+2*(cj q*t*y).re)
      theorem weighted_two_edge_moments (w : ι → ℝ) (φ ψ : ι → ℂ) (a b c : ℂ)
          (hφ : ∀ i, normSq (φ i) = 1)
          (hV : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ F : ℂ → ℂ, ∑ i, (w i:ℂ)*(F (ψ i)*(φ i)^k) = 0) :
          (∑ i, w i*(2*((a+b*ψ i)*φ i).re+2*(c*ψ i).re)) = ∑ i, w i*(2*(c*ψ i).re) ∧
          (∑ i, w i*(2*((a+b*ψ i)*φ i).re+2*(c*ψ i).re)^2) =
            ∑ i, w i*(2*normSq (a+b*ψ i)+(2*(c*ψ i).re)^2) ∧
          (∑ i, w i*(2*((a+b*ψ i)*φ i).re+2*(c*ψ i).re)^3) =
            ∑ i, w i*(6*(2*(c*ψ i).re*normSq (a+b*ψ i))+(2*(c*ψ i).re)^3)

      theorem sum_eq_zero_of_shift (f : ZMod N → ℂ) (s : ZMod N) (ω : ℂ) (hω : ω ≠ 1)
          (h : ∀ j, f (j+s) = ω*f j) : ∑ j : ZMod N, f j = 0
      theorem shift_vanish (u w : ZMod N) (o : ℕ) (how : o • w = 0)
          (hou : 4 ≤ addOrderOf (o • u)) (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (F : ℂ → ℂ) :
          ∑ j : ZMod N, (((N:ℝ)⁻¹:ℝ):ℂ)*
            (F (ZMod.stdAddChar (w*j))*(ZMod.stdAddChar (u*j))^k) = 0
      theorem stdAddChar_pow_of_nsmul_eq_zero (w : ZMod N) (o : ℕ) (how : o • w = 0)
          (j : ZMod N) : (ZMod.stdAddChar (w*j))^o = 1

- 2026-11-26 12:39 CET: **DONE. `twoEdgeEstimate` IS PROVED WITH NO HYPOTHESES** (both
  orders, two and three). All seven files built on the VM on the first attempt:
  `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-123822-36624.log lines=24`
  (`lake build Erdos513.CyclicTwoEdgeOrderTwo Erdos513.CyclicTwoEdgeOrderThree
  Erdos513.CyclicTwoEdgeAxioms`, "Build completed successfully (3519 jobs)").
  `#print axioms` (from that log):

      'Erdos513.CyclicTwoEdge.twoEdgeEstimate' depends on axioms: [propext, Classical.choice, Quot.sound]
      'Erdos513.CyclicTwoEdge.normalized_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
      'Erdos513.CyclicTwoEdgeOrderTwo.weighted_order_two' depends on axioms: [propext, Classical.choice, Quot.sound]
      'Erdos513.CyclicTwoEdgeOrderThree.weighted_order_three' depends on axioms: [propext, Classical.choice, Quot.sound]
      'Erdos513.CyclicTwoEdgeShift.shift_vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
      'Erdos513.CyclicTwoEdgeMoments.weighted_two_edge_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
      'Erdos513.CyclicTwoEdgeAlgebra.order_two_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
      'Erdos513.CyclicTwoEdgeAlgebra.order_three_loss' depends on axioms: [propext, Classical.choice, Quot.sound]

  Only diagnostic: one linter warning, an unused simp argument `add_zero` at
  `CyclicTwoEdgeOrderTwo.lean:27` (left as is so that the files on disk are exactly the
  ones that were kernel-checked). No `sorry`, `admit`, `axiom`, `native_decide`,
  `unsafe`, `implemented_by` in any file (grep clean).

## Deliverable and how to use it

    import Erdos513.CyclicTwoEdge
    -- namespace Erdos513.CyclicTwoEdge
    theorem twoEdgeEstimate : CyclicPeakEstimates.TwoEdgeEstimate

Use `Erdos513.CyclicTwoEdge.twoEdgeEstimate` wherever a hypothesis
`hte : CyclicPeakEstimates.TwoEdgeEstimate` is carried, e.g.
`ResidueClassGap.gap_classification hrf CyclicTwoEdge.twoEdgeEstimate ...`. The statement
of `TwoEdgeEstimate` was not changed or weakened.

## Files (all STABLE — do not edit; add new files instead)

| file | lines | main statements |
| --- | --- | --- |
| `CyclicTwoEdgeAlgebra.lean` | 115 | `quintic_nonneg`, `order_two_core`, `lossFactor_lower`, `order_two_loss`, `order_three_loss` |
| `CyclicTwoEdgeMoments.lean` | 98 | `shifted_square`, `shifted_cube`, `normSq_two_edge`, `weighted_two_edge_moments` |
| `CyclicTwoEdgeShift.lean` | 61 | `sum_eq_zero_of_shift`, `shift_vanish`, `stdAddChar_pow_of_nsmul_eq_zero` |
| `CyclicTwoEdgeOrderTwo.lean` | 124 | `order_two_pointwise`, `weighted_order_two` |
| `CyclicTwoEdgeOrderThree.lean` | 135 | `re_mul_re`, `order_three_square`, `order_three_cube`, `weighted_order_three` |
| `CyclicTwoEdge.lean` | 109 | `normalized_bound`, `twoEdgeEstimate` |
| `CyclicTwoEdgeAxioms.lean` | 10 | `#print axioms` of the above |

Signatures of the last three proof files:

    -- Erdos513.CyclicTwoEdgeOrderTwo  (δ_i = s i = ±1, mean zero)
    theorem weighted_order_two (w : ι → ℝ) (φ : ι → ℂ) (s : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
        (hw1 : ∑ i, w i = 1) (hφ : ∀ i, normSq (φ i) = 1) (hs : ∀ i, s i^2 = 1)
        (hs0 : ∑ i, w i*s i = 0)
        (hV : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ F : ℂ → ℂ,
          ∑ i, (w i:ℂ)*(F ((s i:ℝ):ℂ)*(φ i)^k) = 0)
        (p q t : ℂ) (hS : normSq p+normSq q+normSq t = 1) :
        (∑ i, w i*‖p+(q+t*((s i:ℝ):ℂ))*φ i‖) ≤
          1-(1/5:ℝ)*(normSq p*normSq q+normSq p*normSq t)

    -- Erdos513.CyclicTwoEdgeOrderThree  (δ³=1, first two moments zero)
    theorem weighted_order_three (w : ι → ℝ) (φ ψ : ι → ℂ) (hw : ∀ i, 0 ≤ w i)
        (hw1 : ∑ i, w i = 1) (hφ : ∀ i, normSq (φ i) = 1) (hψ : ∀ i, normSq (ψ i) = 1)
        (hψ3 : ∀ i, (ψ i)^3 = 1)
        (hψm : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∑ i, (w i:ℂ)*(ψ i)^k = 0)
        (hV : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ F : ℂ → ℂ, ∑ i, (w i:ℂ)*(F (ψ i)*(φ i)^k) = 0)
        (p q t : ℂ) (hS : normSq p+normSq q+normSq t = 1) :
        (∑ i, w i*‖p+(q+t*ψ i)*φ i‖) ≤
          1-(1/5:ℝ)*(normSq p*normSq q+normSq p*normSq t)

    -- Erdos513.CyclicTwoEdge
    theorem normalized_bound (u w : ZMod N) (o : ℕ) (ho : o = 2 ∨ o = 3)
        (how : addOrderOf w = o) (hou : 4 ≤ addOrderOf (o • u)) (p q t : ℂ)
        (hS : normSq p+normSq q+normSq t = 1) :
        (∑ j : ZMod N, (N:ℝ)⁻¹*‖p+(q+t*ZMod.stdAddChar (w*j))*ZMod.stdAddChar (u*j)‖) ≤
          1-(1/5:ℝ)*(normSq p*normSq q+normSq p*normSq t)
    theorem twoEdgeEstimate : CyclicPeakEstimates.TwoEdgeEstimate

## How the proof differs from the paper's wording (no change of statement)

- "Conditionally on δ, χ ranges over a rotated polygon of order ≥ 4" is formalized as the
  invariance of the uniform law on `ZMod N` under `j ↦ j+o`: it fixes `δ_j` (`o•(r2-r1)=0`)
  and multiplies `χ_j` by `ω=stdAddChar (o•(r1-r0))`, and `ω^k≠1` for `k=1,2,3`
  because `4 ≤ addOrderOf (o•(r1-r0))`; hence `E[F(δ)χ^k]=0` for every `F` (`shift_vanish`).
- Order two is done without the variable `t=J/(2A(1-A))`: with `X=2A(1-A)` the bound
  `J≤(1-A)²` is `A(X+2J)≤X`, and the paper's quintic appears in homogeneous form
  `X⁵-X⁴J-2X³J²+53X²J³+64XJ⁴+20J⁵≥0`; the cases `A=0,1` are the branch `v₂=0`.
- Order three uses `2Re(c³) ≤ 2|c|³ ≤ (B+C)BC` and
  `A(1-A)/20+BC(3-11A)/16 ≥ 0` exactly as in the paper.

## Not done

Nothing in this stream's deliverable is open. (I did not touch `ResidueClassGap` or any
assembly file; plugging `twoEdgeEstimate` in for `hte` is the assembly stream's edit.)
