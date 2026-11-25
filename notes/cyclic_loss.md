# Finite-probability square-root losses for Section 8

## Scope and attribution

The moment bounds and loss factor formalized here are used in Section 8.1 of
Howe, Huffman, Kohlmeyer and Kruer, *The sharp constant in the Erdős
maximum-term problem*, [Hexagon 2611.00583v1](https://hexagonmath.org/2611.00583v1).
`lean/Erdos513/CyclicLoss.lean` is a new algebraic formalization prepared in
this project. The inequalities remain attributed to the manuscript; the
explicit factorization proofs below are the route used to check them in Lean.

The module proves the finite-probability estimates themselves, including the
weighted Jensen step and its boundary cases. Cyclic character moment
identities are not assumed without being exposed: the specialization that
uses those identities lists them explicitly as hypotheses.

## 1. Global cubic and quintic square-root upper bounds

For every real `z≥−1`, Lean proves

\[
\sqrt{1+z}\le P_3(z)
=1+\frac z2-\frac{z^2}{8}+\frac{z^3}{16}
\]

and

\[
\sqrt{1+z}\le P_5(z)
=1+\frac z2-\frac{z^2}{8}+\frac{z^3}{16}
-\frac{5z^4}{128}+\frac{7z^5}{256}.
\]

Both bounds hold on the whole domain `[-1,∞)`, which is stronger than the
`[-1,1]` domain needed for the manuscript's two-character application.

Put `s=√(1+z)`. Then `s≥0` and `z=s²−1`. The two exact identities used are

\[
16(P_3(s^2-1)-s)=(s-1)^4(s^2+4s+5),
\]

\[
256(P_5(s^2-1)-s)
=(s-1)^6(7s^4+42s^3+102s^2+122s+63).
\]

Their right sides are nonnegative. Lean verifies the identities by ring
normalization and derives the bounds from explicit nonnegativity proofs.
No unproved Taylor-remainder estimate or derivative sign is required.

## 2. Finite weighted moment losses

Let `w_i≥0`, `∑w_i=1`, and `z_i≥−1` on any finite index type. Assume the
weighted mean `∑w_i z_i=0`. Define

\[
v_2=\sum_iw_i z_i^2,\qquad m_j=\sum_iw_i z_i^j,\qquad
\mathcal L=1-\sum_iw_i\sqrt{1+z_i}.
\]

Summing the two pointwise bounds proves

\[
\mathcal L\ge \frac{v_2}{8}-\frac{m_3}{16},
\]

\[
\mathcal L\ge
\frac{v_2}{8}-\frac{m_3}{16}+\frac{5m_4}{128}-\frac{7m_5}{256}.
\]

In particular, if the third and fifth moments vanish,

\[
\mathcal L\ge\frac{v_2}{8}+\frac{5m_4}{128}.
\]

The specialization `two_component_moment_loss` substitutes the explicit
premises `v₂=2XY` and `m₄=6(XY)²`, yielding

\[
\mathcal L\ge\frac{XY}{4}+\frac{15(XY)^2}{64}.
\]

These are the manuscript's additional two-component coefficients
`(η,ζ)=(1/4,15/64)`. Deriving the moment identities from a cyclic character
of sufficiently large order is separate from this specialization.

## 3. Exact loss factor and supporting lines

The definition `lossFactor` is the manuscript's function

\[
H(z)=\frac1{2(1+\sqrt{1+z})^2}.
\]

The module proves that `H` is positive and decreasing, and proves the exact
identity

\[
1+\frac z2-\sqrt{1+z}=z^2H(z),\qquad z\ge-1.
\]

For every `x≥−1` and every interior point `t>−1`, it also proves

\[
H(x)\ge H(t)-
\frac{x-t}{2\sqrt{1+t}(1+\sqrt{1+t})^3}.
\]

The supporting-line proof is again algebraic. Put `a=√(1+x)≥0`,
`b=√(1+t)>0`, and

\[
D=2b(1+b)^3(1+a)^2>0.
\]

Then the cleared difference is

\[
D\left(H(x)-H(t)+\frac{x-t}{2b(1+b)^3}\right)
=(a-b)^2(a^2+2ab+2a+b^2+3b+1)\ge0.
\]

This proof does not assume convexity and does not require a formal
derivative development for `H`.

## 4. Jensen, convexity and the reweighted moment estimate

For every finite probability law supported on `[-1,∞)`, the module proves

\[
H\left(\sum_iw_i z_i\right)\le\sum_iw_iH(z_i).
\]

If the mean is greater than `−1`, sum the proved supporting-line inequality
at that mean; the centered linear term vanishes. If the mean equals `−1`,
each nonnegative quantity `w_i(z_i+1)` must be zero. Thus every point with
positive weight equals `−1`, and Jensen is an equality. The singular
derivative at the endpoint is therefore handled explicitly.

The `ConvexOn ℝ (Set.Ici (-1)) lossFactor` theorem follows by applying this
finite Jensen inequality to two points. There is no circular use of assumed
convexity in the supporting-line or Jensen proof.

For mean-zero `z`, summing the exact loss identity gives

\[
\mathcal L=\sum_iw_i z_i^2H(z_i).
\]

If `v₂>0`, the formal proof constructs

\[
q_i=\frac{w_i z_i^2}{v_2},
\]

checks `q_i≥0` and `∑q_i=1`, and verifies

\[
\sum_iq_i z_i=\frac{m_3}{v_2}.
\]

Applying the already-proved finite Jensen theorem to this law proves

\[
\boxed{\mathcal L\ge v_2H(m_3/v_2).}
\]

The positive-variance version is `weighted_jensen_loss_of_pos`. The complete
`weighted_jensen_loss` theorem also covers `v₂=0`: Lean's total division
makes the displayed correction zero, and the proof separately establishes
nonnegative loss. A stronger theorem explicitly proves that the loss itself
is zero when the variance is zero.

## Interfaces and verification

All declarations are in namespace `Erdos513.CyclicLoss`. The key endpoints
are `sqrt_le_cubic`, `sqrt_le_quintic`, `weighted_cubic_loss`,
`weighted_even_moment_loss`, `lossFactor_antitone`,
`lossFactor_convexOn`, `weighted_sqrt_loss_identity` and
`weighted_jensen_loss`.

The module's 17 theorem declarations compile in the pinned Lean 4.34.0 /
Mathlib environment. `lean/Erdos513/CyclicLossAxioms.lean` reproduces the
axiom report saved in `notes/cyclic_loss_axioms.txt`. No theorem uses `sorry`,
a custom axiom or a native evaluation shortcut.

## Remaining connection to the cyclic surrogate norms

For an actual scalar cyclic test one must still establish that its normalized
fluctuation `Z=|test|²−1` has mean zero and the required second, third, fourth
and fifth moments. The residue-order thresholds and allowed frequency
relations determine those identities. Additional coefficient inequalities
then give the numerical all-pairs and progression corrections, and the
homogeneous surrogate formulas require their own norm and scaling arguments.
Those steps are not claimed by this finite-probability module.
