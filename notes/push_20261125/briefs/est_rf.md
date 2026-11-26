# Stream `estrf` — the relation-free all-pairs estimate (Section 8.1, tex 388)
Prefix `CyclicRelationFree` (Lean under `lean/Erdos513/`). Notes:
`notes/push_20261125/estrf.md`.
Read `notes/push_20261125/AGENT_BRIEF.md`, then the end of
`notes/push_20261125/cyc.md` (the step-by-step plan for this estimate, naming
the lemmas to reuse), then `lean/Erdos513/CyclicPeakEstimates.lean` for the exact
`Prop` to prove, `CyclicPeakEstimates.RelationFreeEstimate`.
Deliver `theorem relationFreeEstimate : CyclicPeakEstimates.RelationFreeEstimate`
with no hypotheses. Mathematics (tex 388): three residues `0,u,v` with no
nonzero relation `mu+nv=0`, `max(|m|,|n|,|m+n|)≤3`; then `v₂=2(AB+AC+BC)`,
`m₃=12ABC`, `m₃/v₂≤2/3`, and equation `eq:jens` gives the loss
`21(AB+AC+BC)/125`. Pattern to follow: `CyclicSparseMoments.lean`; reuse
`CyclicComparisons.weighted_loss_of_sparse_moment_bound`,
`CyclicPeakBasic.homogenize_three`, `CyclicLoss.lean`, `CyclicMoments.lean`.
Small files, notes after every file that builds, nothing but the stated theorem.
