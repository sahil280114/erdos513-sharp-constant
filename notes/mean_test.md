# Pointwise Taylor cap and actual averaged test

## Completed scope

The three modules `TaylorCap.lean`, `MeanTest.lean`, and
`CurvatureMeanTest.lean` formalize the pointwise Taylor step and the averaged
nonlinear test from Section 12 of Howe–Huffman–Kohlmeyer–Kruer,
Hexagon2611.00583v1. The mathematical comparison remains attributed to those
authors. This Lean implementation was prepared with AI assistance.

These are proved components preceding the spectral Fourier lower bound. They
do not assert that the full sharp maximum-term theorem has been formalized.

## Pointwise Taylor cap

`TaylorCap.quadratic_lower_bound` proves, on an arbitrary convex real domain,

\[
F(x)+F'(x)(y-x)-\frac L2(y-x)^2\le F(y)
\]

from actual first and second derivative hypotheses and `F'' ≥ −L`. The proof
makes `F(t)+(L/2)(t−x)²` convex and proves its supporting-tangent inequality.
It does not assume a Taylor inequality as an input.

`step_gain_le_cap` applies this to `y=x+sF'(x)`. If `F≤C` on the interval of
radius `d`, and `|sF'(x)|≤d`, then

\[
F(x)+\gamma(F'(x))^2\le C,\qquad \gamma=s-Ls^2/2.
\]

Both signs of the step are covered. `nonlinear_test_le_cap_deriv` then proves

\[
F(x)+K(F(x)-C)^2+c(F'(x))^2\le C
\]

from the scalar hypotheses `K,c≥0`, `γ>0`, `C−F(x)≤Dmax`, and
`K Dmax+c/γ≤1`. The statement uses Lean's analytic `deriv`. Its two
differentiability assumptions follow from twice continuous differentiability;
no continuity of the second derivative is required by this proof.

The actual local second-derivative bound, step size, and deficit inputs are
left explicit, to be discharged by the appropriate analytic and numerical
window bounds.

## Actual mean test

`CurvatureMeanTest.actual_mean_test_lower` concerns the actual infinite cyclic
profile `H_k` for every positive period, with

\[
|w|\le153/500,\qquad |w+v_k|\le153/500,\qquad
|v_k|\le\epsilon=101/4000.
\]

Let `H_*` be the constant-curvature profile, `U` its explicit first product
variation, `E₂` its genuine second product variation, and

\[
F_k=|H_k|^2,\quad C=|H_*|^2,\quad
\ell_k=2\Re(\overline{H_*}U_k),\quad
\Delta^2=\langle|v_k|^2\rangle.
\]

At an active base angle, with `|H_*|≤171/100`, `|H_*'|≤b`, and
`2 Re(conj H_* · H_*')=0`, the theorem proves

\[
\begin{aligned}
\left\langle F+K(F-C)^2+c(F')^2\right\rangle
\ge{}&C+\langle\ell\rangle\\
&+\left\langle2\Re(\overline{H_*}E_2)
+h|U|^2+Kp\ell^2+cq(\ell')^2\right\rangle
-b_{\rm err}\Delta^2,
\end{aligned}
\]

where `h=24/25` and `b_err` is exactly
`ScalarComparison.errorBudget K c b p q`. The usual sign and retention
conditions `K,c≥0` and `0≤p,q<1` are explicit.

Both `F′` and `ℓ′` are Lean's actual derivatives. The theorem assumes an actual
`HasDerivAt` fact for the constant-curvature base profile at the chosen angle.
Under that fact, the active-angle pairing condition is precisely the vanishing
derivative of its squared norm. The base active-angle and minimizer facts remain
the responsibility of the theta minimization stage.

## Discharged analytic details

`MeanTest.lean` proves the exact complex identities

\[
F-C-\ell=2\Re(\overline{H_*}E)+|U+E|^2
\]

and the corresponding derivative identity. Their RMS bounds follow from finite
Cauchy–Schwarz and Minkowski, followed by the actual profile bounds already
proved in `CurvatureVariations.lean`. This produces

\[
\|F-C-\ell\|_2\le B_F\Delta,\qquad
\|F'-\ell'\|_2\le B_D\Delta
\]

with the exact expressions `ScalarComparison.valueError` and
`ScalarComparison.derivativeError b`.

The central, value, and derivative square-retention inequalities are then
proved pointwise and averaged. The error pairing with `E−E₂` is controlled by
its proved normalized mean-absolute bound. All penalty coefficients are
proved nonnegative before their error bounds are substituted.

In particular, `actual_mean_test_lower` has no hypotheses assuming the profile
decomposition, derivative decomposition, the RMS error bounds, or the displayed
mean-test inequality. Those obligations are discharged internally.

## Reproducibility and boundary

Main imports:

```lean
import Erdos513.TaylorCap
import Erdos513.CurvatureMeanTest
```

The component audit source is `lean/Erdos513/MeanTestAxioms.lean`; its output is
`notes/mean_test_axioms.txt`. Exact source hashes and the theorem count are in
`notes/mean_test_source_manifest.json`. Every audited theorem uses only the
standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

The spectral Fourier identity and the combined lower bound for the displayed
quadratic form remain separate. The interval certificates, parameter
localization, active-angle minimizer facts, and global entire-function
reduction must all be connected before this component contributes to a full
proof of the sharp theorem. No submission-ready claim is made here.
