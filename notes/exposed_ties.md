# Parseval, finite coefficient bounds and exclusion of triple ties

## Attribution and role

Section 5 of Howe, Huffman, Kohlmeyer and Kruer, *The sharp constant in the
Erdős maximum-term problem*, [Hexagon 2611.00583v1](https://hexagonmath.org/2611.00583v1),
uses a norm cap below `√3` to rule out three simultaneous maximum terms. The
new module `lean/Erdos513/ExposedTies.lean` proves this statement for an actual
entire function, using the existing definitions of its Taylor coefficients,
maximum term and maximum modulus.

The coefficient formula is imported from Tejasvi Singh Tomar's
[maximum-term-bound](https://github.com/tejasvi/maximum-term-bound), tag `v4`,
commit `2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1`, with its Apache-2.0 notices.
The interval Parseval identity is Mathlib's
`hasSum_sq_fourierCoeffOn`. The identification, Bessel bound and tie-exclusion
proofs in this module are new formalizations prepared in this project.

## Actual analytic input, with no assumed Bessel inequality

For an entire function `f` and a positive radius `r`, write

\[
a_k=\frac{f^{(k)}(0)}{k!},\qquad
\mu(r)=\sup_{k\ge0}|a_k|r^k,\qquad
M(r)=\sup_{|z|=r}|f(z)|.
\]

Tomar's `cc f r k` is `a_k r^k` at a nonnegative integer frequency and zero
at a negative frequency. The first theorem identifies it with the normalized
Fourier coefficient of

\[
g(\theta)=f(re^{i\theta})
\]

on the interval `[0,2π]`. This follows from the imported Cauchy coefficient
formula; the exponent and normalization of Mathlib's Fourier convention are
checked explicitly.

The circle restriction is continuous and bounded by the actual `M(r)`.
Consequently it is square integrable on this interval. Mathlib's Parseval
identity then gives the proved series identity

\[
\sum_{k\in\mathbb Z}|c_k(r)|^2
=\frac1{2\pi}\int_0^{2\pi}|f(re^{i\theta})|^2\,d\theta.
\]

Every summand is nonnegative, so every finite coefficient sum is bounded by
the right side. The pointwise maximum-modulus bound bounds that normalized
integral by `M(r)²`. Thus for every finite set `S` of natural-number indices,

\[
\sum_{k\in S}(|a_k|r^k)^2\le M(r)^2.
\]

This is an unconditional theorem for every entire `f` at positive `r`.
Neither Bessel's inequality nor Parseval's identity is a new axiom or an
assumed hypothesis of the module's endpoint.

## Cardinality bound for maximum terms

If every index in a finite set `S` attains `μ(r)`, the preceding bound becomes

\[
|S|\,\mu(r)^2\le M(r)^2.
\]

If `μ(r)>0` and `M(r)/μ(r)<√3`, squaring the strict inequality gives

\[
M(r)^2<3\mu(r)^2.
\]

These two inequalities force `|S|≤2`. The general form requires only an
entire function and positive maximum term, so it applies to a nonzero
polynomial as well. For transcendental entire functions, positivity is
supplied by the project's already-proved `maxTerm_pos` theorem.

The convenient endpoint for the manuscript accepts a constant `C` satisfying

\[
C<\sqrt3,\qquad M(r)\le C\mu(r).
\]

It proves that no three pairwise distinct natural-number indices can all
satisfy `Mt51a.IsMax f r`. That interface includes the nonzero coefficient
condition and domination over every Taylor term, so it agrees with the
existing exposed-index development.

## Lean endpoints

All declarations are in namespace `Erdos513.Analytic`.

| Declaration | Content |
|---|---|
| `cc_eq_fourierCoeffOn` | Identification of scaled Taylor and interval Fourier coefficients for every integer frequency. |
| `circle_memLp_two` | Square integrability of the circle restriction, proved from continuity and the maximum-modulus bound. |
| `hasSum_sq_cc` | Full Parseval identity for the integer-indexed coefficients. |
| `sum_sq_cc_le_maxModulus_sq` | Bessel inequality for any finite set of integer frequencies. |
| `norm_cc_nat` | Agreement between the complex coefficient norm and `Mt51a.term`. |
| `sum_sq_term_le_maxModulus_sq` | Bessel inequality for any finite set of actual Taylor terms. |
| `card_mul_maxTerm_sq_le` | Cardinality times `μ²` is at most `M²` for a finite collection of maximum terms. |
| `card_maximal_terms_le_two_of_pos` | At most two maxima for an entire function with positive `μ` and `M/μ<√3`. |
| `card_maximal_terms_le_two` | Transcendental entire-function version with positivity discharged. |
| `card_isMax_le_two` | The cardinality bound using Tomar's `IsMax` interface. |
| `card_isMax_le_two_of_cap` | The bound under `M≤Cμ` and `C<√3`. |
| `not_three_distinct_isMax` | Direct exclusion of three pairwise distinct simultaneous maximum indices. |

## Verification and boundary

The module compiles in the pinned Lean 4.34.0 / Mathlib environment. Axiom
commands for all 12 theorems are in `lean/Erdos513/ExposedTiesAxioms.lean`; their
output is `notes/exposed_ties_axioms.txt`. There are no `sorry` terms, admitted
lemmas, new axioms or native evaluation shortcuts.

This discharges the triple-tie exclusion itself. The separate new module
`ExposedSequence.lean` uses this result to construct the consecutive late
transition sequence, prove cofinality of its radii and divergence of its
logarithmic plateau lengths. The finite truncation/reversal argument and the
local analytic gap comparisons remain separate parts of the unrestricted
reduction.
