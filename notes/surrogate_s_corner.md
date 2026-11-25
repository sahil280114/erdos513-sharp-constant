# First complete original S-table corner certificate

## Verified endpoint

`Erdos513.SurrogateSCorner.actual_margin_pos`, imported by `Erdos513.SurrogateNormsSCorner`, proves that the actual normalized circle-integral margin for **S-peaks / All-pairs / raw row 2 / (a,b) = (7/10,14/25)** is strictly greater than **1/20**. The comparison constant is `C = 171/100`, the graph weight is `21/125`, and the grid has 256 nodes. This is a single corner, not an entire box or table.

The independently generated directed rational margin is approximately `0.05983439319580538`. Its exact fraction, the three mean bounds, numerator and original JSON hash are in `surrogate_s_corner_generation.json`.

The ordinary Lean build completed with 3773 jobs. `surrogate_s_corner_axioms.txt` audits the actual margin theorem, all main certificate endpoints, and the seven cyclic-cap identifications. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`; there is no native-evaluation oracle or new mathematical axiom.

## What was checked

The original rational row is copied with attribution and source hash. Lean checks all coefficient replacements and the numerator against the row's original transport rule at the chosen rational point. The Laurent range -6,...,6 is represented by coefficient indices 0,...,12; the circle mean is invariant under that common monomial shift.

All 256 phase roots are checked against exact Taylor enclosures. The errors include both Taylor error and the proved error in the rational approximation to pi. The 768 vector sample comparisons (three knots times 256 nodes) use exact rational energies, an upper square-root witness and a lower correction witness. Three shifted fourth frequency moments bound the true quadrature curvature. The final bound combines the root errors, the sample upper bounds and the curvature through the proved angular-integral theorem.

The executable checks use `decide +kernel`, which asks Lean's trusted kernel to reduce the arithmetic proof. They do not use `native_decide` or `decide +native`.

## Computation design

A first monolithic kernel proof was killed with exit 137 after about 64 seconds. The successful version uses balanced proof-transparent lookup tables and explicit equality checkpoints. Exact Fourier samples are proposed as literal rationals and separately checked equal to their computed values. Later norm checks use those literal values, so they do not repeatedly expand the Fourier sums or Taylor roots.

The root and sample proofs are split into groups of 16. Root modules took about three seconds each; sample modules about four seconds each in the serial build. All generation is untrusted: modifying a witness requires the kernel check to pass again.

Reproduce generation with `python audit/certificates/generate_s_surrogate_lean.py` from the project root. Module order is listed in `surrogate_s_corner_build_modules.json`. A normal build of `Erdos513.SurrogateNormsSCorner` checks the assembled result; for a clean environment with limited memory, build the listed modules in sequence.

## Additional analytic endpoints

`Erdos513.SurrogateNormsTransport` proves exact pivot cancellation in the conjugated complex pairing, the known anchor phase convention, and the complete finite coefficient numerator identity. Its final margin theorem explicitly requires the analytic knotwise dual bounds, which are not silently assumed.

`Erdos513.SurrogateNormsRationalGrid` proves the generic numerical verifier's connection to the actual circle integral, including finite Fourier evaluation, root errors and shifted spectral energy.

`Erdos513.SurrogateNormsCyclicCaps` connects the previously proved Euclidean, two-residue fifth/quarter/extra, AP, sparse all-pairs and corrected same-sign cyclic estimates to the exact surrogate norms. These seven theorems have standard-axiom audits.

## Remaining work

This endpoint does not establish the source's S table or D table. Remaining tasks include all other corner data, explicit parameter derivative bounds for each raw-row transport, positive full-box margins, the non-row prunes, table coverage, and the final actual three-knot dual and global analytic connections. It does not prove the universal Erdős 513 upper bound.

The formulas and raw data remain attributed to Howe–Huffman–Kohlmeyer–Kruer, Hexagon 2611.00583v1. The Lean implementation, directed rational witnesses, staged verification method, and integration proofs were prepared with AI assistance. The imported interval Taylor kernel retains its separate Apache-2.0 attribution to Tejasvi Singh Tomar.
