# Actual second derivative window margins

The module `Erdos513.Certificates.SpectralWindowInfinite` proves the two
numerical angular-window inequalities in Section 12 for the actual infinite
profile and its first two derivatives.

Write `H`, `Hp`, and `Hpp` for the actual sums
`RawSpectral.full .H w 1 y`, `RawSpectral.full .Hp w 1 y`, and
`RawSecondDerivative.hSecond w y`. Define

\[
\begin{aligned}
\mathcal L(w,y)={}&
2\operatorname{Re}(\overline H H'')+2|H'|^2
-4\varepsilon A_x|H'|\\
&-2\varepsilon(AA_{xx}+A_1|H''|+\varepsilon A_1A_{xx}),
\end{aligned}
\]

with the exact source constants

\[
\varepsilon=101/4000,\quad A=171/100,\quad A_1=13/5,
\quad A_x=91/10,\quad A_{xx}=34.
\]

Throughout the full `q,t` box

\[
q\in[.28010,.28040],\qquad t\in[.43450,.43472],\qquad w=q\,e(t),
\]

the proved results are:

| Lean theorem | Angular parameter range | Strict conclusion |
|---|---|---|
| `zero_window_curvature_lower` | `y ∈ [391/400,1]` | `-6 < baseCurvatureLower w y` |
| `interior_window_curvature_lower` | `y ∈ [563/1000,713/1000]` | `-14 < baseCurvatureLower w y` |

The generic theorem is `actual_second_derivative_margin`. All three are in
namespace `Erdos513.Certificates.SpectralWindows`.

## What the certificate proves

The graph preserves the original 2,050 instructions and adds 128. The new
instructions compute the finite second angular derivative, add its two
actual tail coordinates, and evaluate the second derivative expression.

The checker uses seven leaves for the zero window and four for the interior
window. Every leaf checks 2,178 graph instructions and 15 reciprocal or
square-root witnesses. The total is 23,958 checked transitions, 165 witness
uses, and 55 positive output tests.

To handle the endpoint where `Hp` may vanish, each leaf proposes two positive
rational numbers `U,V`. The five outputs certify

\[
U>0,\quad V>0,\quad U^2-|H'|^2>0,\quad V^2-|H''|^2>0,
\]

and the desired curvature expression with `U,V` substituted for the two
norms. Thus `|H'|≤U` and `|H''|≤V` follow from checked inequalities. The
proof then removes these two proposed upper bounds by real arithmetic.
They are not hypotheses in the final theorem.

The graph's finite second-derivative sum is identified exactly with
`RawSecondDerivative.finiteHSecond`. Its omitted terms are the actual
`hSecondError`, whose real and imaginary parts are proved smaller than
`10^-12`. The pre-existing raw `H` and `Hp` formulas are transferred through
the unchanged prefix and their previously proved finite identities. Every
error input is consequently filled with an actual bounded infinite tail.

At the `y=1` endpoint, the proposed square-root witnesses are chosen to keep
their lower endpoints nonnegative. Their acceptance is checked by the same
proved integer square-root checker. No numerical root evaluation is trusted
as an axiom.

## Scope of application

`RawSecondDerivative.squared_profile_second_derivative` identifies the first
two terms of `baseCurvatureLower` with the actual second derivative of the
constant-profile squared norm at `arccos(sqrt y)`. `AngularWindows` provides
the transfer to the actual angular windows using `y=cos²x`.

The window certificate proves the displayed lower-margin expression with
the fixed number `A=171/100`. To apply it to an arbitrary perturbed profile,
the separate perturbation argument must supply the base amplitude cap
`‖H‖≤A` and the zero/first/second derivative deviation bounds. The certificate
does not independently assert the base cap throughout the parameter box.

These results complete these numerical window margins, not the complete
Erdős 513 sharp theorem.

## Reproduction and provenance

```bash
python scripts/certificates/generate_spectral_windows.py
python scripts/certificates/emit_spectral_windows.py
python scripts/certificates/build_spectral_window_leaves.py --workers 2
python lean/run_lake.py build Erdos513.Certificates.SpectralWindowInfinite
```

The generators are untrusted. The emitted data, finite checks, coverage,
semantic identities, and final mathematical conclusions are checked in Lean.
The completed source files are included; no regeneration is needed to build
the saved project. Axiom audit source is
`lean/Erdos513/Certificates/SpectralWindowAxioms.lean`.

Logs are `logs/spectral_window_leaf_builds.json`,
`logs/spectral_window_infinite_build.log`, and
`logs/spectral_window_axioms.log`. Source hashes are in
`notes/spectral_window_manifest.json`.

The mathematical comparison and constants are credited to Howe, Huffman,
Kohlmeyer, and Kruer, *The sharp constant in the Erdős maximum-term problem*,
Hexagon2611.00583v1. Original sources and license are preserved. This new
formalization was prepared with AI assistance at the user's request.
