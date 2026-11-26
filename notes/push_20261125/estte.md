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
