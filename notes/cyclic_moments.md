# Actual cyclic two-character moment bounds

## Attribution and scope

`lean/Erdos513/CyclicMoments.lean` formalizes the two-residue cyclic estimates
in Section 8.1 of Howe, Huffman, Kohlmeyer and Kruer, *The sharp constant in
the Erdős maximum-term problem*,
[Hexagon 2611.00583v1](https://hexagonmath.org/2611.00583v1).
This is a new formalization prepared with AI assistance in November 2026.
The mathematical estimate remains attributed to the manuscript.

The final theorem proves the actual cyclic estimate. It does not assume
the required orthogonality or moment identities as additional hypotheses.
The module uses the finite-probability inequalities already proved in
`CyclicLoss.lean` and Mathlib's standard additive character on `ZMod N`.

## Final endpoint

Let `N>0`, let `χ` be the standard additive character on `ZMod N`, and let
`r₀,r₁` be residues with

\[
\operatorname{ord}(r_1-r_0)\ge6.
\]

For arbitrary complex `p,q`, set

\[
A=\sqrt{|p|^2+|q|^2}.
\]

The theorem `cyclic_two_residue_extra_bound` proves

\[
\frac1N\sum_{j\in\mathbb Z/N\mathbb Z}
 |p\chi(r_0j)+q\chi(r_1j)|
\le
A-\frac{|p|^2|q|^2}{4A^3}
 -\frac{15|p|^4|q|^4}{64A^7}.
\]

Lean's division by zero convention makes the right side zero when `A=0`;
the proof handles that case separately by proving `p=q=0`. Thus the theorem
requires no hidden nonvanishing assumption. This is the manuscript's extra
two-component bound with `(η,ζ)=(1/4,15/64)`.

## Proof components

The module first proves exact real-part identities for an arbitrary complex
number `b`:

\[
\begin{aligned}
(2\Re b)^2&=2\Re(b^2)+2|b|^2,\\
(2\Re b)^3&=2\Re(b^3)+6|b|^2\Re b,\\
(2\Re b)^4&=2\Re(b^4)+8|b|^2\Re(b^2)+6|b|^4,\\
(2\Re b)^5&=2\Re(b^5)+10|b|^2\Re(b^3)+20|b|^4\Re b.
\end{aligned}
\]

Ring normalization checks these identities. For any finite weighted phase
law satisfying `∑w=1`, `|φ|=1`, and `∑wφᵏ=0` for `1≤k≤5`, they imply

\[
\mathbb E Z=0,\quad \mathbb E Z^2=2|a|^2,\quad
\mathbb E Z^3=0,\quad \mathbb E Z^4=6|a|^4,\quad
\mathbb E Z^5=0,
\qquad Z=2\Re(a\phi).
\]

The generic statement is `weighted_fluctuation_moments`. The cyclic
specialization `cyclic_fluctuation_moments` discharges all its hypotheses.
Indeed, if `1≤k<ord(r)`, then `k•r≠0`; primitivity of the standard additive
character gives

\[
\sum_j\chi(rj)^k=\sum_j\chi((kr)j)=0.
\]

The order assumption six makes this valid simultaneously for all five
needed powers. The uniform weights sum to one because `Fintype.card
(ZMod N)=N`.

For normalized `|p|²+|q|²=1`, the fluctuation of the actual scalar test is

\[
|p+q\phi|^2-1=2\Re(\bar p q\phi).
\]

Consequently `a=bar(p)q`, so `|a|²=|p|²|q|²`. The already proved quintic
loss inequality yields the desired correction. Normalization proves the
homogeneous result, and multiplication by the common unit character
`χ(r₀j)` gives the final two-residue theorem.

## Verification and remaining scope

All 17 theorems compile under the project's pinned Lean 4.34.0 / Mathlib
revision. `CyclicMomentsAxioms.lean` prints their axiom dependencies; the
saved output is `notes/cyclic_moments_axioms.txt`. Every theorem uses only
`propext`, `Classical.choice`, and `Quot.sound`. There are no `sorry`
declarations, extra axioms, numerical oracles, or unproved moment premises
in the final cyclic endpoint.

This module does not prove the convexity or triangle inequality of the
surrogate norm, the three-residue comparisons, or the remaining analytic
and certificate connections needed for the full Erdős 513 theorem.

