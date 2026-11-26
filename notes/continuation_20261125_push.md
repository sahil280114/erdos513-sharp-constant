# Push of 25 November 2026 (evening): milestone 1

The universal sharp upper bound is **still unproved**. No submission has been
made. This note records what the evening push added on top of commit `cf5c5ff`.

## Verified in this milestone

All of the following are in the aggregate import closure and passed
`scripts/verify_project.py` on a clean Linux x86_64 build (Lean 4.34.0, Mathlib
`5ed2965`): **1,604 local modules, 56,467 theorem declarations**, axioms only
`propext`, `Classical.choice`, `Quot.sound`. Record: `notes/build_verification.json`;
logs: `notes/push_20261125/verify_milestone1.log`,
`notes/push_20261125/continuation_axioms_milestone1.log`.

- **Arithmetic comparison closed.** All 333 vertex certificates and the root
  module `Certificates/MixedArithmeticData.lean` compile;
  `MixedArithmeticComparison.arithmetic_test_comparison` proves
  `IncreasingGapReduction.ArithmeticTestComparison`. (One tactic step in the
  generated root module was repaired; the generator template was updated.)
- **Local form of the remaining exclusions.** `LocalKnots.lean` defines three
  consecutive double transitions as a structure and states `PeakExclusion`,
  `DropExclusion`, `RiseFlatExclusion` for it.
- **Final theorem, conditional.** `FinalAssembly.sharp_of_exclusions` proves
  `Target.SharpMaximumTermTheorem` from exactly those three statements.
- **Reversal.** `LocalKnotsReversal.riseFlat_of_drop : DropExclusion → RiseFlatExclusion`
  and `LocalKnots.exists_reversed` (finite Taylor reversal of a local
  configuration), plus symmetry reductions for the peak statement.
- **Local duality with attenuation.** `LocalKnotsDuality.attenuated_margin_nonpos`,
  the common tool for the Section 9 and 10 model inequalities.
- **Table D corner certificates.** `Certificates/SurrogateDCornerFast.lean`
  (`FastData.margin_lower`) is sound and one corner was kernel-checked with it,
  but it costs about 40 s and 9.6 GB per corner, so it is not the production
  format. The replacement is `SurrogateKronecker.lean` (compiled, not yet in the
  aggregate): one packed big-number product per sample.

Hence exactly two mathematical statements remain: `PeakExclusion` (Section 9)
and `DropExclusion` (Section 10).

## Infrastructure added

- `scripts/remote/` drives a build VM over SSH (`push`, `build`, `vm`, `pull`,
  `bootstrap_vm.sh`); connection details live in the untracked
  `scripts/remote/vm.env`. The Mac holds sources only.
- `notes/push_20261125/AGENT_BRIEF.md` and `briefs/` describe the parallel
  streams; each stream keeps a notes file there.

## Stream state when the first batch stopped

Delivered and verified: `assembly`, `reflect`, `localdual`.
Partial: `w2` (`PeakWeightedIdentity.lean`, verified), `cyc`, `w1`, `dropprune`
(statements in their notes only). Not started: `box`, `dropsem`.

## Remaining route

1. Drop: model inequality for actual configurations (`dropsem`), energy and
   known-test prunes (`dropprune`), box interpolation (`box`), the 8,329 vertex
   and 168 fixed-row corner certificates, the box checks and the cover of the
   unit cube per model (all three D box sets are recursive binary partitions, so
   `Certificates/RationalBoxCover` applies).
2. Peak: radial two-point bounds (`w1`), weighted tail bound and small-ratio
   bootstrap (`w2`), residue classification and cyclic caps (`cyc`), the nine
   Table S models and their corner certificates (about 26,000 corners), cover.
3. Then `FinalAssembly.sharp_of_exclusions` and `riseFlat_of_drop` give the
   unconditional theorem; rerun the verifier and only then change its status.

Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer
(Hexagon 2611.00583v1). Reused Lean foundations: Tejasvi Singh Tomar
(Apache-2.0). This push is AI-assisted formalization.

## State at 21:12 CET, 25 November 2026 (stopped by the usage limit)

Committed and verified: `4da8322` (everything above). Everything below is
uncommitted and NOT yet run through `scripts/verify_project.py`.

Built on the VM (exit=0), not yet in the aggregate:
- `SurrogateKronecker.lean`, `SurrogateNatBounds.lean`,
  `Certificates/SurrogateRootRows.lean`, `Certificates/SurrogateDCornerNat.lean`:
  the production corner-certificate format (about 5 s and 4.6 GB per corner).
- `DropCover.lean`: assembles `DropExclusion` from three per-model covers.
- `DropModel*.lean` (stream `dropsem`, finished): `DropModelMargin.drop_margin_nonpos`.
- `DropPrune*.lean` (stream `dropprune`): energy and known-test prunes with
  Boolean box tests and `prune_excludes`; table instantiation was in progress.
- `SurrogateBoxTensor.lean`, `SurrogateBoxLine.lean` (stream `box`); the
  allowance, `boxCheck_sound` and the requested `boxCheck_sound8` were in progress.

Running on the VM in tmux session `dbatch` (needs no agent): all 8,497 Table D
corner certificates, 1,063 modules `Certificates/SurrogateDNat_*`, log
`~/buildlogs/dbatch.log`; 145 modules had passed with no failure at 21:10.
Manifests with every floor: `data/d_corners/*.json`.

Written, not yet usable: `scripts/certificates/generate_d_cover.py` generates
the box modules, the per-model cover trees and `DropExclusionProof.lean`. It
expects `SurrogateBox.boxCheck_sound8` in module `Erdos513.SurrogateBoxCheck8`
(eight explicit corners in index order 4*v0+2*v1+v2); adjust `BOX_IMPORT` and
`BOX_THEOREM` to whatever the `box` stream finally provides.

Streams stopped mid-task (resume each with its notes file under
`notes/push_20261125/`): `dropprune`, `box`, `cyc`, `w1`, `w2`, `smodels`
(brief `briefs/smodels.md`, Table S model definitions), `snum`
(brief `briefs/snum.md`, Table S corner certificates).

To finish `DropExclusion`: `box` delivers `boxCheck_sound8`; run
`generate_d_cover.py`; build `Erdos513.DropExclusionProof` on the VM; add it to
the aggregate; rerun the verifier; commit. `PeakExclusion` needs the peak
streams above plus the ninth Table S model (real exponents), box interpolation
and prunes for Table S, and the Table S covers.

## State at 21:40 CET, 25 November 2026 (stopped again by the usage limit)

Still committed and verified: `4da8322` only. New since the 21:12 entry, all
built on the VM, none yet through `scripts/verify_project.py`:
- `SurrogateBox.lean`, `SurrogateBoxBounds.lean`, `SurrogateBoxCheck8.lean`
  (stream `box`): `SurrogateBox.boxCheck_sound8`, the last missing Table D lemma.
- `DropPruneBoxes.lean` and parts: all 559 prune-box theorems
  `DropPrune.Box.prune_<model>_<index>`.
- `SurrogateSModels.lean`, `SurrogateSModelsChecks.lean` (stream `smodels`):
  the eight integer-exponent Table S models.
- `DropCover.lean` gained `excluded_unit`; `scripts/certificates/generate_d_cover.py`
  is final and was run: 329 box modules `Certificates/SurrogateDBox_*`, three
  cover modules `Certificates/SurrogateDCover_*`, and `DropExclusionProof.lean`
  are generated.

VM jobs running without any agent (tmux): `dbatch` (corner certificates,
782 of 1,063 modules passed, no failure, at 21:36) and `dbox1` (box checks and
covers for Order-2 and Orders-3-to-5; first modules passed at 2.6 s per box).

Exact remaining steps for `DropExclusion`, all mechanical:
1. when `dbatch` has finished, build on the VM
   `Erdos513.Certificates.SurrogateDCover_order6up` and then
   `Erdos513.DropExclusionProof` (use `LEAN_NUM_THREADS` of about 20);
2. add `import Erdos513.DropExclusionProof` to `lean/Erdos513.lean`, add
   `#print axioms Erdos513.dropExclusion` to `ContinuationAxioms.lean`;
3. run `scripts/verify_project.py` on the VM, pull `notes/build_verification.json`,
   commit (the 1,063 corner modules, 329 box modules and the rest are untracked).
After that only `PeakExclusion` remains. Streams stopped mid-task: `smodels`
(Part B), `snum`, `s9` (brief `briefs/s9.md`), `box` (new task `briefs/sbox.md`),
`cyc`, `w1`, `w2`. Not yet assigned: Table S prunes, the nine covers and the
final assembly of `PeakExclusion` (weak exclusion with the reflection disjunct
for the symmetric models; see the coordinator's design in the session log).

# Milestone 2 (26 November 2026, 02:29 CET): Section 10 is proved

`Erdos513.dropExclusion : DropExclusion` is proved and in the aggregate.
`scripts/verify_project.py` passed on the VM: **3,041 local modules, 180,037
theorem declarations**, axioms only `propext`, `Classical.choice`, `Quot.sound`
(`notes/build_verification.json`, `notes/push_20261125/verify_milestone2.log`,
`notes/push_20261125/continuation_axioms_milestone2.log`).
`FinalAssembly.sharp_of_peakExclusion : PeakExclusion → Target.SharpMaximumTermTheorem`
therefore reduces the full target to the single Section 9 statement
`PeakExclusion`. The full sharp target is **still unproved**.

How Section 10 is assembled (`DropCover.lean`, `DropExclusionProof.lean`):
- `DropModelMargin.drop_margin_nonpos`: for every capped equal-gap drop
  configuration and every complex raw row, the Table D model margin at the
  configuration's parameter point is nonpositive (duality with attenuation,
  gauge by rotation and unit factors, conjugation).
- Corner certificates: 8,497 kernel-checked lower bounds of the model margin
  (`Certificates/SurrogateDNat_*`, 1,063 modules; manifests `data/d_corners/`).
  Sample totals use Kronecker packing (`SurrogateKronecker.lean`,
  `Certificates/SurrogateRootRows.lean`, `SurrogateNatBounds.lean`,
  `Certificates/SurrogateDCornerNat.lean`): about 5 s per corner.
- Box interpolation: `SurrogateBox.boxCheck_sound8` turns eight corner bounds
  and one Boolean into a positive margin on the whole box; its allowance equals
  the independent audit's value. 5,247 boxes (`Certificates/SurrogateDBox_*`).
- Prunes: 559 energy and known-test boxes (`DropPruneBoxes.lean`).
- Cover: each model's boxes form a recursive binary partition of the unit cube;
  one theorem per node (`Certificates/SurrogateDCover_*`).

Remaining: `PeakExclusion` only. In progress (uncommitted, built on the VM,
not in the aggregate): `SurrogateSModels*`, `PeakModel*`, `PeakRadial*`,
`PeakWeighted*`, `CyclicPeak*`, `ResidueClass*`, `SurrogateS9*`,
`SurrogateSNatBounds`. Stream notes and briefs: `notes/push_20261125/`.
