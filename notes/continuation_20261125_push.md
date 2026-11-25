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
