# Section 7 mixed tests and conditional global reduction

Original mathematical source: Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, *The sharp constant in the Erdős maximum-term problem*, Hexagon2611.00583v1, Section 7. The Lean implementation and alternative certificate machinery were prepared with AI assistance. This is an intermediate, conditional closure, not a claim that the full theorem has been formalized.

## Frozen files

- `lean/Erdos513/MixedGapResidues.lean`
- `lean/Erdos513/MixedFourier.lean`
- `lean/Erdos513/MixedTransport.lean`
- `lean/Erdos513/MixedTest.lean`
- `lean/Erdos513/MixedTelescoping.lean`
- `lean/Erdos513/MixedBlockExclusion.lean`
- `lean/Erdos513/MixedCyclicSynthesis.lean`
- `lean/Erdos513/MixedSeparatedFiber.lean`
- `lean/Erdos513/MixedSeparatedIntegral.lean`
- `lean/Erdos513/IncreasingGapReduction.lean`

The entry point is `import Erdos513.IncreasingGapReduction`. All 79 theorem endpoints passed the normal combined build and `#print axioms`; only Lean/mathlib's standard `propext`, `Classical.choice`, and `Quot.sound` occur. The audit output is `notes/mixed_gap_axioms.txt`; exact source hashes are in `notes/mixed_gap_source_manifest.json`.

## Actual completed mathematical content

The modules construct the eight-term Section 7 Fourier test from actual maximum-term knots of an entire function. They prove exact radial coefficient transport, unit phases, the two cancellation identities, actual Fourier duality, and the 224-knot telescoping contradiction. There are no formal placeholders standing in for the integral or the actual Taylor coefficients.

A complete arithmetic residue dichotomy distinguishes four distinct nonzero residues from the arithmetic case and proves a relative cyclic order of at least 10001 in the latter case. In the separated case the actual root-of-unity fiber mean is bounded by the one-variable majorant integral using finite Fourier orthogonality and Cauchy-Schwarz. The actual four distinguished coefficients give the parameter bound x²+y²≤1 by Bessel.

The global modules connect the local mixed inequalities, explicit absence of local peak/drop/rise-flat patterns, and a reciprocal-gap nonsummability condition to eventually constant gaps and then to the existing actual capped bilateral model.

## Precisely remaining premises

**Continuation, 25 November 2026:** items 1 and the reflection/length portion
of item 3 below are now proved. Use
`MixedGapReductionVerified.bilateral_of_gap_comparisons` for the strengthened
assembly. Its remaining gap-comparison premises are
`ArithmeticTestComparison`, `NoLatePeak`, `NoLateFlatDrop`, and
`NoLateRiseFlat`. The original entry point below remains unchanged as part of
the supplied checkpoint. See [the continuation record](continuation_20261125.md)
for the new endpoints and their audit.

1. `MixedSeparatedIntegral.SeparatedIntegralComparison`: the actual normalized integral I(S) satisfies (43/25) I(S) < 2+S/3 for 0≤S≤1. This is the first finite numerical assertion still to discharge.
2. `IncreasingGapReduction.ArithmeticTestComparison`: the actual eight-term mean inequality for arithmetic residues with sufficiently large relative cyclic order. Its two-variable norm certificate and finite-polygon comparison still need formalization.
3. Local peak and flat/drop exclusions, finite-window reflection, and the length bound producing reciprocal-gap nonsummability remain explicit in the global assembly. Other branches own the local peak/drop norm tables. This branch will also construct reflection/truncation and the length bound.

These premises are stated as hypotheses in theorems or as definitions of propositions. None is introduced as an axiom or asserted proved.
