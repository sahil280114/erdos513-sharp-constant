# Stream `box` — box interpolation theorem for Table D
Prefix: `SurrogateBox`. Notes: `notes/push_20261125/box.md`. Budget: ~4 h.

Paper: tex 433-444 (interpolation, vertex-dependent raw rows, coverage) and
tex 577 (how Table D boxes use it). The exact arithmetic to mirror is the
independent audit `audit/certificates/verify_d_rows.py` (derivative bounds and
the mixed allowance `w²MB₂/8 + wDB₁/4`); table margins are as small as 2e-7, so
the Lean allowance must be no larger than the audit's.
Existing Lean: `SurrogateTensorRemainder.lean` (`SeparatelyAffine`,
`norm_remainder_le`, `interpolant_margin_lower`), `SurrogateNormsProductInterpolation`,
`SurrogateNormsBoxInterpolation`, `SurrogateNormsParameterCertificates`,
`SurrogateMonomialRows`, `SurrogateDModels` (`Model`, `columns`, `Raw`, `margin`),
`DropParameters.complexMargin` (margin for complex raw rows).

Deliver, for every `m : SurrogateDModels.Model`:
1. `allowance : Model → (lo hi : Fin 3 → ℚ) → (rows : (Fin 3 → Bool) → Raw) → ℚ`,
   a kernel-computable rational (exact formulas; use rational upper bounds of
   powers at box endpoints, `22/7` for π), covering both vertex-dependent rows
   and fixed rows (all eight equal).
2. `theorem box_margin_lower`: if `0≤lo i≤hi i≤1` and `L : ℚ` satisfies
   `(L:ℝ) ≤ SurrogateDModels.margin m (rows v) (corner lo hi v)` at all eight
   corners `v`, then for every real `p` in the closed box there is a complex raw
   row `raw` (the tensor interpolant of the eight rows at `p`) with
   `(L:ℝ) - allowance m lo hi rows ≤ DropParameters.complexMargin m raw p`.
3. A Boolean/decidable box check `boxCheck m lo hi rows L : Bool` (or a `Prop`
   with a `Decidable` instance that `decide +kernel` evaluates quickly) with
   `0 < L - allowance`, plus its soundness lemma, ready for generated data.
   Test it with `decide +kernel` on one real box of
   `references/original/source/anc/D-equal-gaps-01.json` (write a tiny
   generator under `scripts/certificates/SurrogateBox_*.py`, stdlib only,
   `python3 -u`) using made-up corner lower bounds, and report the kernel time.
Do not generate table data in bulk; the coordinator does that.
