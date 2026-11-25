# Actual active-weight and first angular derivative bounds

The main theorem is
`Erdos513.Certificates.SpectralWeight.actual_weight_and_derivative_bounds`,
in `lean/Erdos513/Certificates/SpectralWeightInfinite.lean`.

For every

\[
q\in[.28010,.28040],\quad t\in[.43450,.43472],\quad
y\in[.633,.643],\qquad w=q\,e(t),
\]

define

\[
g(w,y)=2\operatorname{Re}\bigl(\overline{H(w,y)}\,U(w,1,y)\bigr),
\qquad
\lambda(w,y)=\frac{-g(w,y)}{g(w,1)-g(w,y)}.
\]

Here `H`, `U`, and `Hp` are the actual infinite sums in `RawSpectral`, not
their finite truncations. Lean proves

\[
g(w,1)>0>g(w,y),\qquad
\frac7{25}<\lambda(w,y)<\frac3{10},\qquad
|H'(w,y)|<\frac65.
\]

`gradient_eq_real_derivative` identifies `g` with the actual derivative of
the full squared profile under real curvature displacement. It uses the
complex differentiability and termwise differentiation results in
`RawCurvatureDerivative.lean`.

`activeWeight_cancels_gradient` proves the exact real-direction identity

\[
\lambda g(w,1)+(1-\lambda)g(w,y)=0.
\]

Cancellation in the second real direction still requires the minimax
critical equations. This certificate does not assert those equations or
prove existence of the minimizer.

## Certificate and semantic checks

The new graph retains the original 2,050 instructions as an unchanged
prefix and appends 16 instructions. A structural theorem proves equality
of every prefix value with the original graph value. The exact graph
identities identify the five outputs with

\[
g_0,\quad -g_1,\quad
\frac{18}{25}(-g_1)-\frac7{25}g_0,\quad
\frac3{10}g_0-\frac7{10}(-g_1),\quad
\frac{36}{25}-|H'|^2.
\]

Five dyadic interval leaves cover the entire interior `y` range at frequency
parameter `X=1`. Every leaf checks 2,066 graph instructions and 13 reciprocal
or square-root witnesses. Thus the proof checks 10,330 node transitions,
65 witness uses, and 25 positive outputs. All finite acceptance facts use
Lean kernel reduction. No original graph source is modified.

The actual omitted tails are substituted using the previously proved
`RawSpectral.error_coordinates` and full finite-sum semantic bridge. The
strict bounds on `lambda` follow by ordinary real arithmetic with the
proved positive denominator. The norm inequality follows from the strict
squared-norm bound.

## Reproduction and attribution

```bash
python scripts/certificates/generate_spectral_weight.py
python scripts/certificates/build_spectral_weight_leaves.py --workers 2
python lean/run_lake.py build Erdos513.Certificates.SpectralWeightInfinite
```

The untrusted generation and build scripts are included. Logs are
`logs/spectral_weight_leaf_builds.json`, `logs/spectral_weight_infinite_build.log`,
and `logs/spectral_weight_axioms.log`. The source hash manifest is
`notes/spectral_weight_manifest.json`.

The mathematical inequalities are from Section 12 of Howe, Huffman,
Kohlmeyer, and Kruer, *The sharp constant in the Erdős maximum-term problem*,
Hexagon2611.00583v1. Original sources and their license are preserved. The
new formalization was prepared with AI assistance at the user's request;
the original theorem and method remain attributed to those authors.

These weight bounds are one component of the sharp comparison. The complete
Erdős 513 target is not proved by this certificate alone.
