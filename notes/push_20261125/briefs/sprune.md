# Stream `sprune` — prune boxes of Table S
Prefix `PeakPrune` (Lean under `lean/Erdos513/`), generator
`scripts/certificates/PeakPrune_generate.py`, manifests `data/s_prunes/`.
Notes: `notes/push_20261125/sprune.md`.
Read `notes/push_20261125/AGENT_BRIEF.md`, then `notes/push_20261125/dropprune.md`
(the same job for Table D, finished: `DropPruneMiddle`, `DropPruneEnergy`,
`DropPruneTests`, `DropPruneBoxDefs`, `scripts/certificates/DropPrune_generate.py`
are your templates), then `notes/push_20261125/smodels.md` (parameters of each
Table S model for a configuration: `PeakModelParameters.lean`), `w1.md`
(`PeakRadialExclusions.lean`, `PeakRadialBound.lean`) and `w2.md`.
Paper: tex 529-531. Exact prune arithmetic of the independent audit:
`audit/arithmetic_gaps/verify_sd_geometry_prunes.py`. Data:
`references/original/source/anc/S-peaks.json` (`prune` field of each box).

Prune kinds and their content (cap `C₁=171/100`, `T=C₁²-2`):
- `energy` (models 1-8): `a_lo^(2r)+b_lo^(2s₁)>T` contradicts the
  four-coefficient middle-knot Parseval bound (first prove the general
  inequality for any peak configuration: the squared magnitudes of the two
  exterior tied coefficients at the middle knot sum to at most `C²-2`);
- `central-energy` (ninth model): `a_lo^(16u_hi)+b_lo^(16(1-u_lo))>T`, with
  certified rational lower bounds of the real powers;
- `radial`, `two-point` (ninth model): the two-point exclusions of stream `w1`;
- `weighted-two-point` (ninth model, 4 boxes): the weighted exclusion of stream
  `w2`; if it is not available yet, take it as ONE explicit named hypothesis;
- `reflection` (`a_lo>b_hi`, symmetric models only): no analytic content here;
  deliver only the fact that every point of such a box has first coordinate
  greater than the second. The assembly handles it by reversal.
Deliver per-box theorems for every prune box of all nine models, in one uniform
shape per model family (state it in your notes; index = position in the model's
`boxes` list), kernel-checked, with a manifest, and build them all on the VM.
