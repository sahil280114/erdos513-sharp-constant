# Sparse coefficient arithmetic and the all-pairs loss constant

## Attribution and exact scope

`lean/Erdos513/CyclicComparisons.lean` proves the coefficient inequalities
used for the sparse triple `{0,j,3j}` in Section 8.1 of Howe, Huffman,
Kohlmeyer and Kruer,
[Hexagon 2611.00583v1](https://hexagonmath.org/2611.00583v1).
This is a new formalization prepared with AI assistance in November 2026.

The module proves the sparse rational inequality and its conversion to a
finite-probability loss bound. Its final theorem explicitly assumes the
third-moment inequality. It does not yet identify the moments of the
actual three-character scalar test. That distinction is material: this
file alone is not a proof of the full sparse cyclic comparison.

## Exact rational ratio

For every `u,v≥0`, the module proves

\[
\frac{3u^2(u+2)v}
 {(1+(1+u^2)v)(1+u^2+u^2v)}
\le\frac{3u^2(u+2)}{(1+u+u^2)^2}
\le\frac{17}{16}.
\]

Both denominators are strictly positive, including at zero parameters.
The first inequality follows from the exact identity

\[
(1+(1+u^2)v)(1+u^2+u^2v)-v(1+u+u^2)^2
=(1+u^2)(1-uv)^2\ge0.
\]

For the second inequality, put `s=u−1≥−1`. Clearing the positive
denominator reduces it to

\[
P(s)=17s^4+54s^3+15s^2-30s+9\ge0.
\]

Lean checks the following explicit decompositions by ring normalization:

\[
\begin{aligned}
P(s)&=17s^4+(1+s)(9-39s)+54s^2(1+s),&&-1\le s\le0,\\
P(s)&=17s^4+(s-1/3)^2(54s+51)+10/3-2s,&&0\le s\le1/2,\\
P(s)&=17s^4+54(s-1/2)^3+96(s-1/2)^2
       +(51/2)(s-1/2)+9/2,&&s\ge1/2.
\end{aligned}
\]

Every summand is nonnegative on its stated interval.

## The numerical constant is proved exactly

For the loss factor already defined in `CyclicLoss.lean`,

\[
H(t)=\frac1{2(1+\sqrt{1+t})^2},
\]

the module proves

\[
H(17/16)\ge21/250.
\]

The exact rational comparison uses
`√(33/16)≤23/16`, obtained by squaring nonnegative quantities. Thus

\[
H(17/16)\ge\frac1{2(1+23/16)^2}
=\frac{128}{1521}\ge\frac{21}{250}.
\]

No decimal approximation is used. Monotonicity of `H`, already proved in
`CyclicLoss.lean`, extends the bound to every `t≤17/16`.

## Probability endpoint and remaining moment bridge

For an arbitrary finite probability law `w_i≥0`, `∑w_i=1`, supported on
`z_i≥−1` with mean zero, write

\[
v_2=\sum_iw_i z_i^2,\qquad m_3=\sum_iw_i z_i^3.
\]

The theorem `weighted_loss_of_sparse_moment_bound` assumes explicitly

\[
m_3\le(17/16)v_2
\]

and proves

\[
1-\sum_iw_i\sqrt{1+z_i}\ge(21/250)v_2.
\]

The positive-variance case combines the exact weighted Jensen theorem
with the preceding bound on `H(m₃/v₂)`. The zero-variance case uses the
already proved nonnegative loss and is handled separately.

In the manuscript's actual sparse cyclic application one still needs the
character moment calculation, the identity `v₂=2(AB+AC+BC)`, and the
conversion of its cubic moment bound to the proved rational expression.
These additional steps are not hidden in the theorem statement.

All seven theorems compile under the project's pinned toolchain. The
axiom audit in `notes/cyclic_comparisons_axioms.txt` records only
`propext`, `Classical.choice`, and `Quot.sound`.
