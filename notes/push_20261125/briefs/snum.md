# Stream `snum` — kernel-checked corner certificates for Table S
Prefixes: `SurrogateSNat` (Lean, under `lean/Erdos513/` and
`lean/Erdos513/Certificates/`), `scripts/certificates/generate_s_corners_nat.py`,
`data/s_corners/`. Notes: `notes/push_20261125/snum.md`.

Goal: for every comparison box of the eight integer-exponent Table S models,
kernel-checked lower bounds of the model margin at each box corner, in the
same production format the coordinator built for Table D. Port, do not
redesign. The Table D pipeline (all built, all yours to read):

- `SurrogateKronecker.lean`: Kronecker-packed sample energies; `natTotal` is
  already generic in the number of components; `natTotal_eq` links it to the
  semantic `sampleSum` for 19 modes on the 512 grid.
- `Certificates/SurrogateRootRows.lean`: the shared literal root-row table.
- `SurrogateNatBounds.lean`: natural-number sample bounds for the Table D norms
  (`sqrtFast`, `rootNat`, `graphNat`, `extraNat`, soundness, `natBound`).
- `Certificates/SurrogateDCornerNat.lean`: `NatData` and `NatData.margin_lower`.
- `Certificates/SurrogateDCorner.lean`, `SurrogateDCornerFast.lean`: the
  semantic pieces they build on (`roundError`, `roundedOf`).
- `scripts/certificates/generate_d_corners_nat.py` (+ `generate_d_corners_fast.py`):
  the witness generator; `data/d_corners/*.json` its manifests.
A Table D corner costs about 5 s and 4.6 GB in the kernel.

Kernel-speed rules learned the hard way (measurements in the coordinator's log):
per-sample code must use only accelerated natural-number operations
(`+ * / % -`, comparisons) and `if`; no `Nat.log2` (1.6 ms per call), no
recursion with fuel (`sqrtUp` costs 3.5 ms; `sqrtFast` 0.3 ms), no `Int`
arithmetic in the sample loop, no `Finset.sum` over the grid.

Deliver, in this order:
1. `SurrogateSNatBounds.lean`: natural-number bounds on component energies,
   with soundness against the genuine norms, for every Table S sample norm:
   three components: Euclidean, AP (`complexAP`, coordinate 0 the middle;
   integer model `SurrogateComputedSamples.apBound` / `apCheck_sound`), complete
   graph with weight 21/125, star graph with weight 1/5 (`starKernel`, centre
   coordinate 0; integer model `graphBound` / `graphCheck_sound`);
   two components: Euclidean, complete graph 1/5, complete graph 1/4.
   This part does not depend on the model definitions; start here.
2. `Certificates/SurrogateSCornerNat.lean`: the `NatData` analogue for the
   Table S models defined by stream `smodels` in `SurrogateSModels.lean`
   (being written now; wait for it to be marked STABLE in
   `notes/push_20261125/smodels.md`, and take the JSON weight-index conventions
   from that notes file). Cap constant `171/100`. Use the 512 grid and 19 modes
   for all models (the table uses 256 points and degree 6 or 7 for some; a
   finer grid and zero-padded modes are valid and keep one root table).
3. `generate_s_corners_nat.py`: for every box of those eight models that has a
   `row`, a certificate at each box corner (4 corners for the two-parameter
   models, 8 for the three-parameter ones), deduplicating identical
   (row, point) pairs; eight certificates per Lean module; a manifest
   `data/s_corners/<model>.json` with each certificate's exact floor, row id,
   point and module; one import-list module per model. Stdlib only, `python3 -u`.
4. Smoke test: two certificates per model built on the VM; report time and
   memory per certificate. Do NOT start the full batch; tell the coordinator
   (SendMessage to `main`) the module count and wait, because the VM's cores
   are shared.
The ninth model (coincident order ≥4, real exponents) is out of scope here.
