# Actual two-residue bounds at relative orders two, three and four

`lean/Erdos513/CyclicTwoBounds.lean` formalizes the basic two-residue
comparisons in Section 8 of Howe, Huffman, Kohlmeyer and Kruer,
*The sharp constant in the Erdős maximum-term problem*,
Hexagon2611.00583v1. The bounds retain their original mathematical attribution;
the new Lean work was prepared with AI assistance at the user's request.

For arbitrary complex coefficients `p,q`, put
`S=|p|²+|q|²` and `E=|p|²|q|²`. Let `χ` denote the actual standard character
on a positive cyclic period `N`. For actual residues `r₀,r₁`, the file proves:

| Relative additive order of `r₁-r₀` | Theorem | Bound on the normalized cyclic mean |
| --- | --- | --- |
| At least 2 | `cyclic_two_residue_euclidean_bound` | `sqrt S` |
| At least 3 | `cyclic_two_residue_fifth_bound` | `sqrt S - E/(5*(sqrt S)^3)` |
| At least 4 | `cyclic_two_residue_quarter_bound` | `sqrt S - E/(4*(sqrt S)^3)` |

The mean in each row is

\[
\frac1N\sum_{j\in\mathbb Z/N\mathbb Z}
|p\chi(r_0j)+q\chi(r_1j)|.
\]

These are homogeneous statements with all zero-coefficient cases included.
They do not leave moment conditions as hypotheses. The stronger order-at-least-six
bound, with its additional fourth-degree loss, remains in the previously
verified `CyclicMoments.lean`.

## Derived moments and losses

After normalizing `S=1`, the fluctuation is `2 Re(a χ)` for `a=conj(p)*q`.
Its first moment vanishes when the relative character is nontrivial. The
first two phase cancellations give exact variance `2|a|²`; the cubic moment
is derived as twice the mean of `Re((a χ)^3)`.

At relative order at least three, unit phases and `|a|≤1/2` bound the cubic
moment by half the variance. The already formalized Jensen loss applies, and
this module proves the exact rational inequality `H(1/2)≥1/10`, giving the
`1/5` coefficient. At order at least four, the third phase moment itself
vanishes, and the cubic tangent loss gives the `1/4` coefficient. At order
at least two, the nonnegative mean-zero square-root loss gives the Euclidean
bound. All three are transferred to arbitrary amplitudes by an explicit
homogeneity theorem and to arbitrary residue pairs by a pointwise unit-factor
identity.

## Verification and remaining scope

The module builds with the pinned toolchain. All 15 explicitly declared
theorems are audited by `CyclicTwoBoundsAxioms.lean`; the output is retained in
`cyclic_two_bounds_axioms.txt`. Only the standard three axioms are used.

These results prove the scalar cyclic comparisons. Convexity and norm
properties of the surrogate formulas, quadrature interpolation, and the
remaining global sharp-theorem steps are separate obligations.
