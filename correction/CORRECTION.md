# Section 9.2 correction

This note accompanies Howe, Huffman, Kohlmeyer and Kruer,
*The sharp constant in the Erdős maximum-term problem*,
[Hexagon 2611.00583v1](https://hexagonmath.org/2611.00583v1), CC BY 4.0.
It corrects a local classification on printed page 15. The original proof remains
attributed to those authors.

## The false classification

The original same-sign relation paragraph treats both `(1,1)` and `(1,2)` as
arithmetic-progression cases. The relation

\[
u+2v=0\pmod E
\]

does not in general make `{0,u,v}` a three-term arithmetic progression. For
example, in `Z/13Z`, take `u=1`, `v=6`. The relation holds, yet none of `0,1,6`
is the midpoint of the other two. Both nonzero residues and their difference have
order 13, so this is within the branch at issue. Peak gaps `(12,13,6)` realize
these exterior residues.

The Lean file `lean/Erdos513/Correction.lean` proves the relation, distinctness,
orders and the stronger finite assertion that no start or step in `ZMod 13`
represents this set as an affine arithmetic progression.

## Replacement

From `u=-2v`, the involution `r↦v-r` gives

\[
\{0,u,v\}\longmapsto\{0,v,3v\}.
\]

Thus `(1,2)` is a sparse case. Moreover `ord(u)` divides `ord(v)`. In the relevant
finite cyclic group this implies `ord(u)≤ord(v)`. Since at least one original
exterior order is at least 10, the sparse step `v` has order at least 10.

The sparse cyclic estimate in Section 8 therefore routes this configuration to
the existing symmetric all-pair norm. Its unit radial ceilings remain valid.
The correction requires no reordering of radial anchors and no new certificate.
The swapped relation `2u+v=0` follows by interchanging the two variables.

The independent audit replayed all 81 boxes in this all-pair model: 48 directed
comparisons and 33 prunes. All required inequalities passed; the minimum checked
angular margin exceeds 0.0017764236. These are exact checker results, separate
from the algebraic assertions proved in Lean.

## Files and formal scope

- `section9_correction.patch`: the exact one-paragraph replacement.
- `main_corrected.tex`: separately marked copy with this patch applied.
- `lean/Erdos513/Correction.lean`: the affine identity, involution, order bound
  and counterexample, all with complete proofs.
- `lean/Erdos513/CyclicSparseMoments.lean`: the actual sparse cyclic mean
  estimate and its direct application to this corrected branch, with all
  character moments and zero-amplitude cases discharged.
- `audit/analytic_reduction/s_exact_all_pairs.json`: exact replay results.

The general Lean theorem
`Erdos513.sameSignRelation_reflection_image` is valid in every additive
commutative group. `Erdos513.sameSignRelation_finite_step_order_at_least`
supplies the finite-group order condition. These results correct the local
classification. The additional theorem
`Erdos513.CyclicSparseMoments.corrected_same_sign_residue_bound` connects it
to the claimed cyclic mean inequality through a pointwise norm-preserving
reflection. The subsequent finite-table and entire-function reductions remain
separate obligations; this correction does not prove the entire analytic problem.
