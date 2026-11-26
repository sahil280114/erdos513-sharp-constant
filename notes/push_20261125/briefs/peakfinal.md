# Stream `peakfinal` — Table S covers and the assembly of `PeakExclusion`
Prefixes: `PeakCover`, `PeakExclusion` (Lean under `lean/Erdos513/`),
`Certificates/SurrogateSBoxes*` and `Certificates/SurrogateSCover*` (generated),
`scripts/certificates/generate_s_cover.py`. Notes: `notes/push_20261125/peakfinal.md`.

This is the last step of the whole project: `PeakExclusion` (defined in
`LocalKnots.lean`) is the only statement still open; with it
`FinalAssembly.sharp_of_peakExclusion` gives the full target.

Read first: `notes/push_20261125/AGENT_BRIEF.md`; then the finished Table D
analogue, which is your template end to end: `lean/Erdos513/DropCover.lean`,
`scripts/certificates/generate_d_cover.py`, `lean/Erdos513/DropExclusionProof.lean`
(an `Excluded` predicate on parameter points, comparison leaves from the model
inequality plus the box check, prune leaves, one theorem per node of a
recursive binary partition, a root theorem, the final exclusion). Then the notes
of the streams whose results you assemble, all under `notes/push_20261125/`:
`smodels.md` (model definitions; the model inequalities `PeakModelThree`,
`PeakModelTwo`, `PeakModelNine` with their exact hypotheses), `cyc.md`
(classification of Section 9.2 and the cyclic caps), `sprune.md` (per-box prune
theorems), `sbox.md` (box-check soundness theorems), `snum.md` and `s9.md`
(corner certificates: names, manifests `data/s_corners/*.json`,
`data/s9_corners/coincident4.json`), `w1.md` and `w2.md` (radial bounds, the
bootstrap `u>1/46`), `reflect.md` (`LocalKnots.exists_reversed`,
`peakExclusion_of_first_le_last`). Paper: tex 447-549.

Facts already established by the coordinator: every one of the nine Table S box
sets is a recursive binary partition of its ambient box (`[0,1]²` for the six
three-component models, `[0,1]³` for coincident orders 2 and 3,
`[3/8,199/200]²×[1/46,1/2]×[0,1]` for the ninth), so the tree construction of
`generate_d_cover.py` applies in 2, 3 and 4 dimensions;
`Certificates/RationalBoxCover.lean` is generic in the dimension. Box kinds per
model: `row` (comparison, one fixed raw row, 4/8/16 corners), and prunes
`energy`, `reflection`, `radial`, `central-energy`, `two-point`,
`weighted-two-point`. All corner certificates are being kernel-checked on the VM
now (two batches, about 20,000 certificates).

Deliver:
1. `PeakCover.lean`: the exclusion predicates and leaf/split/root lemmas for
   the three families (two, three and four parameters). `reflection` boxes
   (`a_lo>b_hi`, present only in the symmetric models Euclidean, AP-middle-F,
   All-pairs, Two-edges-F, Coincident-2) carry no analytic content: use a weak
   predicate "excluded or first coordinate greater than second" in the tree,
   and remove the second alternative at the end by reversing the configuration
   (the reversed configuration is in the same model class with the two radial
   parameters exchanged).
2. `generate_s_cover.py`: box modules (one theorem per comparison box from the
   corner certificates and the `sbox` soundness theorem) and one cover module
   per model, as for Table D. Generate everything; build only a small sample
   and tell the coordinator the module lists for the batch.
3. Per-model theorems "no peak configuration in this model's class", then
   `PeakExclusionProof.lean` with `theorem peakExclusion : PeakExclusion`,
   combining the classification, the orientation reductions by reversal, the
   bootstrap and the nine per-model theorems.
Other streams are still running. Work in this order: infrastructure and
generator first (they depend only on built files), then the per-model and final
theorems as the other streams mark their files STABLE. Whatever is still
missing when you reach it becomes an explicit, clearly named hypothesis of a
theorem `peakExclusion_of_…`, listed plainly in your notes and report; never a
`sorry`.
