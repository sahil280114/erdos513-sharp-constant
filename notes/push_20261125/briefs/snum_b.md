# Stream `snum` (second agent) — finish the Table S corner certificates
You continue a stream whose first agent was stopped by a usage limit. Read, in
this order: `notes/push_20261125/AGENT_BRIEF.md`, the original brief
`notes/push_20261125/briefs/snum.md`, the predecessor's notes
`notes/push_20261125/snum.md` (it records what is built, a naming decision and
the plan), and `notes/push_20261125/smodels.md` (model conventions and the JSON
weight-index map). Keep the same prefixes and the same notes file; append to it.

Done by the predecessor: item 1, `lean/Erdos513/SurrogateSNatBounds.lean`
(built, STABLE). Yours: items 2, 3 and 4 of the original brief, for the eight
integer-exponent models of `SurrogateSModels.lean` (`Three`: six models on
`Fin 3`; `Two`: order2 and order3 on `Fin 2`, whose norms are literally the
Table D norms, so `SurrogateNatBounds.natBound` applies).
The Table D pipeline is the template and is now fully validated: all 8,497
Table D corner certificates passed the kernel with zero failures
(`Certificates/SurrogateDCornerNat.lean`, `scripts/certificates/generate_d_corners_nat.py`,
about 5 s and 4.6 GB per corner, eight certificates per module).
Counts to expect from the independent audit (distinct (row, corner) pairs):
Euclidean 316, AP-middle-F 232, AP-middle-H 228, All-pairs 141, Two-edges-F 141,
Two-edges-G 247, Coincident-2 2,232, Coincident-3 2,078; total 5,615.
Certificate statement shape the box stream expects:
`(F:ℝ) ≤ Three.margin m raw (fun i => (p i:ℝ))` with `p : Fin 3 → ℚ` (third
coordinate 0 for the Three models) and `(F:ℝ) ≤ Two.margin m raw (fun i => (p i:ℝ))`.
After the smoke test (two certificates per model, time and memory recorded),
generate ALL modules and the manifests, do not build them, and report the
module list / import-list module names to the coordinator in your final report:
the coordinator starts the VM batch.
