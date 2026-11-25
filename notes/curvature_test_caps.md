# Actual nonlinear caps on all three active angles

## Scope and attribution

`CurvatureTestCap.lean` and `CurvatureWindowCaps.lean` complete the local upper
test argument in Section 12 of Howe–Huffman–Kohlmeyer–Kruer,
Hexagon2611.00583v1. The comparison, its constants, and its angular windows are
attributed to those authors. This Lean implementation was prepared with AI
assistance.

The result is conditional on explicit theta critical equations and global
profile caps. It does not prove existence, uniqueness, or global minimality of
the theta parameters, and it does not assert the sharp maximum-term theorem.

## Actual analytic estimates

Write `H` for the constant-curvature profile and `G_k` for the difference between
the actual cyclic profile and `H`. The earlier product-series modules prove

\[
|G_k|\le\epsilon A_1,\qquad
|G_k'|\le\epsilon A_x,\qquad
|G_k''|\le\epsilon A_{xx},
\]

with

\[
\epsilon=101/4000,\quad A_1=13/5,\quad A_x=91/10,\quad A_{xx}=34.
\]

`CurvatureTestCap.lean` proves that the actual profiles and their first
derivatives are differentiable everywhere, hence the squared profiles
`F_k=|H+G_k|²` and their first derivatives are differentiable everywhere too.
These analytic facts are derived from the convergent series; they are not
additional assumptions in the cap theorem.

At an active angle, with `|H|≤A=171/100`, `|H′|≤b`, and
`2 Re(conj(H) H′)=0`, `actual_derivative_cap` proves

\[
|F_k'|\le
2\epsilon\bigl(A A_x+b A_1+\epsilon A_1 A_x\bigr).
\]

`actual_deficit_cap` proves

\[
|H|^2-F_k\le
2A\epsilon A_1-(\epsilon A_1)^2<111/500.
\]

This deficit proof does not require a lower bound on `|H|`. It treats the
cases `|H|≥ε A₁` and `|H|≤ε A₁` separately, using the reverse triangle
inequality in the first case.

`actual_second_derivative_lower` proves the precise perturbation allowance
used by the source certificate:

\[
\begin{aligned}
F_k''\ge{}&2\Re(\overline H H'')+2|H'|^2
-4\epsilon A_x|H'|\\
&-2\epsilon\bigl(A A_{xx}+A_1|H''|+
\epsilon A_1 A_{xx}\bigr).
\end{aligned}
\]

This follows by expanding the actual squared norm, retaining the nonnegative
term `2|G′|²`, and bounding the four remaining perturbation pairings. The
certificate's proposed intermediate norm bounds are not assumed here.

## Connection to the interval certificates

`CurvatureWindowCaps.lean` identifies the actual base value, first-derivative
norm and second derivative at a central angle `x` with the raw infinite series
at `y=cos²x`. It handles negative angles using evenness of the constant profile
and oddness of its derivative. No evenness of the perturbed profiles is used.

The already checked `SpectralWindowInfinite` certificates then supply

\[
F_k''(x)\ge-6\quad\text{if }|x|\le3/20,
\]

and

\[
F_k''(x)\ge-14\quad\text{if }|x-a|\le7/100,
\]

where the second statement applies to either signed interior angle
`a=±arccos(√y*)`, with `y*∈[633/1000,643/1000]`.

The zero window maps into `cos²x∈[391/400,1]`; each interior window maps into
`cos²x∈[563/1000,713/1000]`. These inclusions and the restriction to the
central half-period are proved analytically in Lean.

## Stable endpoint and its exact hypotheses

Main import:

```lean
import Erdos513.CurvatureWindowCaps
```

The endpoint is
`Erdos513.CurvatureWindowCaps.actual_weighted_mean_test_cap`.

For every positive period `L`, put `w=q·Theta.arc t`,
`a=arccos(√y)`, and `C=Theta.activeNorm q t²`. The hypotheses are:

1. `Target.parameterBox q t y`, namely the source's rational parameter box.
2. `Target.criticalEquations q t y`, including the interior stationarity,
   equal active values, and gradient determinant equation.
3. `∀k, ‖w+v k‖≤153/500`.
4. `∀k, ‖v k‖≤101/4000`.
5. `∀x, ‖baseProfile w x‖≤171/100`.
6. `∀x k, profileValue w v x k≤C`.
7. `0≤weight≤1`.

The global amplitude and profile-cap hypotheses in items 5–6 are intentional:
they belong to the separate minimizer and comparison setup. No curvature,
derivative, deficit, Taylor inequality, raw-series tail, or interval-certificate
premise remains in the endpoint.

Define the actual tests

\[
T_0(k)=F_k(0)+\frac{14}{5}(F_k(0)-C)^2+
\frac{31}{1000}(F_k'(0))^2,
\]

and

\[
T_{\pm}(k)=F_k(\pm a)+\frac15(F_k(\pm a)-C)^2+
\frac{17}{500}(F_k'(\pm a))^2.
\]

The theorem proves

\[
\lambda\langle T_0\rangle+
\frac{1-\lambda}{2}\bigl(\langle T_+\rangle+
\langle T_-\rangle\bigr)\le C.
\]

The stronger per-angle and pointwise caps are also available as
`actual_zero_test_cap`, `actual_interior_test_caps`, and
`actual_three_mean_test_caps`.

## Audit and remaining comparison

The two modules contain 35 named theorems. Their audit source is
`lean/Erdos513/CurvatureWindowCapsAxioms.lean`; the output is
`notes/curvature_window_caps_axioms.txt`. The exact source hashes are in
`notes/curvature_window_caps_source_manifest.json`. Every audited theorem uses
only `propext`, `Classical.choice`, and `Quot.sound`; the sources contain no
`sorry`, additional axioms, or kernel-bypassing computation.

The next comparison step combines this upper cap with the actual averaged
lower test, cancellation of the weighted first variation, and the spectral
quadratic-form lower bound. The theta minimizer and global entire-function
reduction remain separate obligations. The existence of these components
does not by itself establish a prize-ready full formalization.
