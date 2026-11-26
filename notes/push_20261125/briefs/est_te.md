# Stream `estte` — the two-edge estimate (Section 8.1, tex 397-405)
Prefix `CyclicTwoEdge` (Lean under `lean/Erdos513/`). Notes:
`notes/push_20261125/estte.md`.
Read `notes/push_20261125/AGENT_BRIEF.md`, then the end of
`notes/push_20261125/cyc.md` (the step-by-step plan for this estimate, naming
the lemmas to reuse), then `lean/Erdos513/CyclicPeakEstimates.lean` for the exact
`Prop` to prove, `CyclicPeakEstimates.TwoEdgeEstimate`.
Deliver `theorem twoEdgeEstimate : CyclicPeakEstimates.TwoEdgeEstimate` with no
hypotheses. Mathematics (tex 397-405): samples `p₀+(p₁+δp₂)χ`, δ over the roots
of order two or three, χ conditionally on a rotated polygon of order at least
four; order two: `v₂=2A(1-A)+J`, `m₃=6AJ`, the polynomial identity
`(1+5t)D²-12tD-9t²=1-t-2t²+53t³+64t⁴+20t⁵≥0`; order three:
`v₂=2(A(B+C)+BC)`, `m₃≤12ABC+(B+C)BC` and the tangent lower bound; both give
the loss `A(1-A)/5` resp. `A(B+C)/5`. Existing tools: `CyclicLoss.lean`
(equation `eq:jens`), `CyclicMoments.lean`, `CyclicTwoBounds.lean`,
`CyclicComparisons.lean`, `CyclicPeakBasic.lean`.
Small files, notes after every file that builds, nothing but the stated theorem.
If one of the two orders is finished and the other is not when you must stop,
say exactly which in the notes.
