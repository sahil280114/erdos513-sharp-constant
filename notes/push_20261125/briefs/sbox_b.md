# Stream `sbox` — box interpolation for Table S (fresh start)
Read `notes/push_20261125/AGENT_BRIEF.md`, then the task brief
`notes/push_20261125/briefs/sbox.md`, then the notes of the stream that solved
the same problem for Table D, `notes/push_20261125/box.md`, and its files
(all STABLE, read-only): `SurrogateBoxTensor.lean`, `SurrogateBoxLine.lean`,
`SurrogateBoxAllowance.lean`, `SurrogateBoxColumns.lean`, `SurrogateBoxBounds.lean`,
`SurrogateBox.lean`, `SurrogateBoxCheck8.lean`. That design is validated: all
5,247 Table D comparison boxes are passing the kernel through
`SurrogateBox.boxCheck_sound8` at about 2.6 s per box, and its allowance equals
the audit's value exactly.
Your prefix is `SurrogateSBox`; notes file `notes/push_20261125/sbox.md`.
Model definitions: `SurrogateSModels.lean` (conventions in
`notes/push_20261125/smodels.md`) and, for Part 2, `SurrogateS9Model.lean`
(built). Corner certificates you will be fed have the shape
`(F:ℝ) ≤ Three.margin m r (fun i => (p i:ℝ))`, `(F:ℝ) ≤ Two.margin m r (fun i => (p i:ℝ))`
and, for the ninth model, a lower bound of its `margin9` at a rational point
(see `notes/push_20261125/s9.md` for the exact name once it exists).
Do Part 1 completely (both families, tested on the tightest real box of each
model) and mark it STABLE before Part 2.
