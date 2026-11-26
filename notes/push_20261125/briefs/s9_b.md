# Stream `s9` (second agent) — corner certificates of the ninth Table S model
You continue a stream whose first agent was stopped by a usage limit. Read, in
this order: `notes/push_20261125/AGENT_BRIEF.md`, the original brief
`notes/push_20261125/briefs/s9.md`, and the predecessor's notes
`notes/push_20261125/s9.md` (they lag behind: `lean/Erdos513/SurrogateS9Model.lean`
and `SurrogateS9ModelChecks.lean` ARE built on the VM; read the Lean files for
the actual definitions). Keep the same prefixes and notes file; first bring the
notes up to date with the exact signatures of the built model file and mark it
STABLE.

Yours: Part B of the original brief — rational power enclosures, the corner
certificate structure with `margin_lower`, the generator for all 14,466
distinct (row, corner) pairs of the 1,216 comparison boxes of `Coincident-4`,
and a four-certificate smoke test with measured kernel time and memory.
The Table D pipeline you are porting is now fully validated: all 8,497 Table D
corner certificates passed the kernel with zero failures
(`Certificates/SurrogateDCornerNat.lean`, `SurrogateNatBounds.lean` with
`graphNat 1 4` for this model's norm, `SurrogateKronecker.lean`,
`scripts/certificates/generate_d_corners_nat.py`; about 5 s and 4.6 GB per
corner, eight certificates per module). The audit's exact arithmetic for this
model is `audit/analytic_reduction/check_s_peaks_exact.py` (`power_iv`,
`transport`). The audit found 26 boxes of this model where its own conservative
bound was positive but below the table's stored floor; that is fine, only
positivity matters, so record your own exact floors in the manifest.
After the smoke test, generate ALL modules and the manifest, do not build them,
and report the module count and import-list module name in your final report:
the coordinator starts the VM batch.
