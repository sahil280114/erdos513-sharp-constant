# Actual sparse cyclic comparison and correction application

`lean/Erdos513/CyclicSparseMoments.lean` formalizes the sparse three-character
comparison in Section 8 of Howe, Huffman, Kohlmeyer and Kruer,
*The sharp constant in the Erdős maximum-term problem*,
Hexagon2611.00583v1. It also connects that comparison to the corrected
same-sign classification in Section 9.2. The mathematical construction and
bound are credited to the manuscript; the correction and new Lean work were
prepared with AI assistance at the user's request.

## Actual theorem

For any positive integer period `N`, a residue `r : ZMod N` whose additive order
is at least ten, and arbitrary complex amplitudes `p,q,t`, let

\[
S=|p|^2+|q|^2+|t|^2,
\qquad E=|p|^2|q|^2+|p|^2|t|^2+|q|^2|t|^2.
\]

The theorem `cyclic_sparse_residue_bound` proves

\[
\frac1N\sum_{j\in\mathbb Z/N\mathbb Z}
|p+q\chi(rj)+t\chi(3rj)|
\le \sqrt S-\frac{21E}{125(\sqrt S)^3}.
\]

Here `χ` is the actual standard complex additive character. The all-zero
amplitude case is handled explicitly; division by zero gives the claimed zero
bound in Lean. There are no assumed real or complex moment identities.

The proof derives the first three moments of the real fluctuation from exact
positive-harmonic decompositions. Relative order at least ten annihilates all
nonconstant harmonics through degree nine. The variance is exactly `2E` in the
normalized case; the cubic moment is bounded by `17/16` times the variance using
the previously proved sparse coefficient ratio. The weighted Jensen loss
theorem then gives the coefficient `21/125`. Homogeneity is proved by explicit
normalization and includes all coefficient-zero cases.

## Corrected classification is connected to the analytic bound

`norm_corrected_reflected_test` proves a pointwise equality of sample norms,
not merely an equality of residue sets. If `u + 2 • v = 0`, conjugation followed
by multiplication by the unit character at `v` takes the original test on
`{0,u,v}` to the sparse test on `{0,v,3v}` with amplitudes
`conj t, conj p, conj q`. The loss uses all three unordered coefficient pairs,
so it is invariant under this permutation and conjugation.

`corrected_same_sign_residue_bound` therefore proves the same cyclic mean
inequality directly for the original test on `{0,u,v}`, assuming only the
relation and `10 ≤ max (addOrderOf u) (addOrderOf v)`. The required sparse-step
order is obtained from the already formalized divisibility result in
`Correction.lean`.

## Verification and remaining scope

The module compiles against the project's pinned Lean and Mathlib versions.
`CyclicSparseMomentsAxioms.lean` audits every explicitly declared theorem in
this module. The output is retained in `cyclic_sparse_moments_axioms.txt`.

This completes this specific cyclic comparison and its correction bridge. It
does not prove the norm convexity and quadrature interpolation claims, all
remaining local exclusion certificates, or the full sharp maximum-term target.
