# Actual arithmetic-progression cyclic comparison

`lean/Erdos513/CyclicAPMoments.lean` formalizes the three-residue
arithmetic-progression estimate in Section 8 of Howe, Huffman, Kohlmeyer and
Kruer, *The sharp constant in the Erdős maximum-term problem*,
Hexagon2611.00583v1. The estimate is credited to that manuscript. The Lean
formalization was prepared with AI assistance at the user's request.

## Proved statement

Let `N` be any positive integer period and let `r : ZMod N` have additive order
at least seven. For arbitrary complex coefficients `p,q,t`, put

\[
S=|p|^2+|q|^2+|t|^2,
\qquad C_{\rm AP}=
\frac{|p|^2|t|^2}{4}+
\frac{|q|^2(|p|-|t|)^2}{16}.
\]

`cyclic_ap_residue_bound` proves the actual cyclic mean inequality

\[
\frac1N\sum_{j\in\mathbb Z/N\mathbb Z}
|p+q\chi(rj)+t\chi(2rj)|
\le\sqrt S-\frac{C_{\rm AP}}{(\sqrt S)^3}.
\]

The additive character `χ` is Lean's standard complex additive character.
All complex phases are unrestricted. Zero coefficients, including the case
`S=0`, are included explicitly. `cyclic_translated_ap_residue_bound` proves
the same statement on every translated progression `{s,s+r,s+2r}`.

## Proof components

The squared scalar test minus its mean has exactly two positive harmonics,

\[
U=\bar p q+\bar q t,\qquad W=\bar p t.
\]

The file derives, rather than assumes, the exact variance and cubic moment

\[
v_2=2(|U|^2+|W|^2),\qquad m_3=6\operatorname{Re}(U^2\bar W).
\]

Only the first six phase moments are needed; order at least seven discharges
them by character orthogonality. In the normalization `S=1`, the file proves
`|W|≤1/2` and the reverse-triangle bound
`|U|²≥|q|²(|p|−|t|)²`. These make the already proved cubic tangent loss dominate
the stated AP correction. Explicit normalization then gives the homogeneous
statement.

## Verification and scope

The module builds with the pinned toolchain. Every one of its 13 explicitly
declared theorems is audited by `CyclicAPMomentsAxioms.lean`; the retained
output `cyclic_ap_moments_axioms.txt` lists only `propext`, `Classical.choice`
and `Quot.sound`.

This is the actual cyclic mean bound. It does not assert the separate claim
that its magnitude formula is a norm, the quadrature interpolation theorem,
or the full sharp maximum-term result.
