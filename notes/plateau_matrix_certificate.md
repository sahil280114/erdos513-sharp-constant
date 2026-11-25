# Section 6: coupled multiplication matrices

The complete six-parameter matrix exclusion is proved in Lean. The main
endpoint is
`Erdos513.Certificates.PlateauMatrixCertificate.compression_impossible` in
`lean/Erdos513/Certificates/PlateauMatrix.lean`.

It uses the two actual `PlateauGram.CompressionBound` predicates for the
rows in the original paper, at cap `171/100`. The other premises are the
explicit parameter bounds `0.41 ≤ x ≤ 0.91`, `0.41 ≤ beta ≤ 0.97`,
`x ≤ beta`, the source's Schur interval for `c`, and the stated unit
coefficient bounds. It concludes `False`. The analytic boundary-cap to
compression-bound implication is provided separately by
`PlateauAnalyticCompression.lean`; no matrix inequality is assumed to have
been verified by an external program.

## Exact verification and smaller certificate

The source uses a fixed-point search through approximately 1.15 million
boxes. The formal certificate combines its principal-minor tests with new
rational quadratic witnesses. A witness is simply a triple of integers
used as an input to the actual 8-by-3 multiplication compression. Lean
checks that its output energy is greater than the allowed input energy
throughout the corresponding box. This is directly incompatible with a
compression bound.

The resulting certificate has **18,382 tree nodes and 9,196 leaves** over
the ten original slabs. Of these leaves, 5,076 use rational quadratic
witnesses; the remainder use interval order, coefficient, or minor tests.
The maximum depth is 26. All fixed-point interval computations use scale
`2^32`, with outward rounding of integer endpoints.

`EndpointInterval.lean` proves the arithmetic enclosure rules, including
squares, positive reciprocals, intersections, and clipping nonnegative
diagonals. `PlateauMatrixIntervals.lean` connects the interval tests to all
seven actual principal minors. `PlateauQuadraticIntervals.lean` connects
the rational witnesses to the actual compression energy. The recursive
certificate proves coverage by midpoint splits, and
`PlateauMatrixCover.lean` proves coverage of the complete rational domain.
All ten slab acceptance theorems use `decide +kernel`.

The generator uses floating-point iteration only to *propose* integer
test vectors. Its proposal is never a trusted proof step: changing any
vector to an invalid one causes its exact Lean check to fail. The tree,
its integer witnesses, and its arithmetic acceptance are all checked by
Lean's kernel. No native computation axiom or external result is used.

## Reproduction and audit

Run `python scripts/certificates/build_plateau_matrix.py` from the project
root to compile the ten slabs sequentially. Sequential compilation avoids
the high peak memory observed when compiling the three largest kernel
reductions simultaneously. After that,
`python run_lake.py build Erdos513.Certificates.PlateauMatrix` in `lean/`
builds the complete endpoint. The successful final normal build covered
3,298 jobs.

`plateau_matrix_axioms.txt` audits 23 endpoint and infrastructure
declarations. Each slab acceptance theorem uses only `propext`; the full
analytic interpretation uses only `propext`, `Classical.choice`, and
`Quot.sound`. Exact tree counts are in
`data/plateau_matrix/tree_statistics.json`; source hashes are in
`plateau_matrix_manifest.json`.

The original theorem, the two matrix rows, and the initial parameter
restrictions remain attributed to Howe, Huffman, Kohlmeyer, and Kruer,
*The sharp constant in the Erdős maximum-term problem*,
Hexagon2611.00583v1. The smaller rational-witness certificate and its Lean
verification are new AI-assisted formalization work. This establishes the
finite matrix exclusion; deriving its hypotheses from the original
entire-function knots is a separate analytic step. It does not alone prove
the universal sharp upper bound.
