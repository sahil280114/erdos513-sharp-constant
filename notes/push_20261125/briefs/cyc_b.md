# Stream `cyc` (second agent) — finish the residue classification
You continue a stream whose first agent was stopped by a usage limit. Read, in
this order: `notes/push_20261125/AGENT_BRIEF.md`, the original brief
`notes/push_20261125/briefs/cyc.md`, the predecessor's notes
`notes/push_20261125/cyc.md`, and `notes/push_20261125/smodels.md` (the Table S
model definitions `SurrogateSModels.lean`, their `sampleNorm`s and coordinate
conventions, and the exact cyclic-cap hypotheses of the model inequalities in
`PeakModelThree.lean` / `PeakModelTwo.lean` / `PeakModelNine.lean`).
Prefixes `ResidueClass`, `CyclicPeak` (existing files are built and read-only;
add new files). Keep the same notes file and append to it; first bring it up to
date, since `CyclicPeakCaps.lean`, `CyclicPeakEstimates.lean` and
`ResidueClassOrders.lean` were built after its last update.

Deliver ONE classification theorem per case of Section 9.2 (tex 510-523),
stated for a peak configuration `K : LocalKnots f` (`K.gap 0<K.gap 1`,
`K.gap 2<K.gap 1`) so that the final assembly can case-split on it:
- non-coincident (`K.gap 0+K.gap 2≠K.gap 1`): a disjunction over the six
  three-component models, each disjunct giving exactly the hypotheses of that
  model's inequality in `PeakModelThree.lean` (its `CyclicCap` for the model's
  `sampleNorm` and residues, and its ceiling conditions), possibly after
  exchanging the roles of the two exterior gaps (state the reversed
  orientation explicitly as separate disjuncts; the assembly handles reversal);
- coincident (`K.gap 0+K.gap 2=K.gap 1`): order 2, order 3, or order ≥4, with
  the cyclic cap of the corresponding two-component norm.
Any Section 8.1 estimate still missing (relation-free all pairs, two-edge) must
be proved or, if long, isolated as one explicit named hypothesis, stated plainly.
