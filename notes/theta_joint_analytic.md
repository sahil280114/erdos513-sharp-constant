# Actual joint theta derivatives

## Scope and attribution

This module formalizes the joint derivative step needed to connect the
validated Newton certificates to the infinite theta series from the
Howe–Huffman–Kohlmeyer–Kruer manuscript, *Hexagon2611.00583v1*.
The Lean formalization is new AI-assisted work prepared at the user's
request in November 2026. It does not claim authorship of the source
theta construction.

The source file is `lean/Erdos513/ThetaJointAnalytic.lean`. It contains
25 proved theorems. Its mathematical domain is the open complex product

\[
\mathcal D=\{(w,z)\in\mathbf C^2: |w|<3/10,\ |z|<2\}.
\]

This domain contains all curvature and real angular values used in the
critical root certificate, including the endpoint angle parameter
\(y=1\). The derivative theorems have no convergence or differentiability
hypotheses: membership in this explicit open set is the only analytic
restriction.

## Definitions and actual derivatives

`ThetaJointJets.Kind` has six values:
`S`, `Sw`, `Sy`, `Sww`, `Swy`, and `Syy`.
The complex extensions `cterm` and `cfull` use the source angular
polynomials and the natural falling curvature coefficients. At real
angular arguments, `cfull_ofReal` identifies these complex sums exactly
with the six full jet sums used by the numerical certificate.

`full_S_eq_innerSeries` further identifies the undifferentiated sum at
\(w=q\,\mathrm{arc}(t)\) with `Theta.innerSeries q t y`.

The continuous complex-linear map

\[
\operatorname{jointDerivative}(a,b)(\delta w,\delta z)
  =a\,\delta w+b\,\delta z
\]

is defined and its operator norm is bounded by \(|a|+|b|\).
The final endpoints are:

| Lean theorem | Actual derivative |
| --- | --- |
| `hasFDerivAt_cfull_S` | \(D S=(S_w,S_y)\) |
| `hasFDerivAt_cfull_Sw` | \(D S_w=(S_{ww},S_{wy})\) |
| `hasFDerivAt_cfull_Sy` | \(D S_y=(S_{wy},S_{yy})\) |

All sums on the right are the actual convergent infinite series.
Restricting scalars to \(\mathbf R\) and composing these maps with the
curvature map \((q,t,y)\mapsto(q\,\mathrm{arc}(t),y)\) supplies the
three-variable chain rules needed for the residual Jacobian.

## Why termwise differentiation is valid

Writing \(T_n=\binom{n+1}{2}\), the proof establishes one explicit
summable majorant for all six complex jet terms on the larger closed
product \(|w|\le3/10\), \(|z|\le2\):

\[
\left|\operatorname{cterm}_{k,n}(w,z)\right|
\le M_n,
\qquad
M_n=100(3/10)^{T_n}60^n.
\]

The curvature falling coefficients are at most \(4^n\). The angular
polynomial and its first two derivatives are bounded by \(2\,15^n\).
The loss of at most two powers of curvature contributes at most the
factor \(100/9\); the argument covers the small indices where natural
subtraction truncates to zero. The source Gaussian summability theorem
proves \(\sum_n M_n<\infty\).

Each first-derivative continuous linear map has norm at most \(2M_n\).
The open product domain is convex, hence preconnected. Mathlib's
`hasFDerivAt_tsum_of_isPreconnected` therefore applies to the term
derivatives. An explicit continuous-linear-map sum identity then
identifies the resulting derivative series with the actual full jets.

## Verification and boundary of this result

The source compiles under the project's pinned Lean and Mathlib versions.
`ThetaJointAnalyticAxioms.lean` audits every one of the 25 named theorems.
There are no admitted proofs, custom axioms, or executable-only decision
procedures in this module.

## Completed real parameter bridge

`lean/Erdos513/ThetaNewtonParameterJets.lean` restricts the complex
derivatives to real scalars and composes them with the actual parameter
map. It contains seven proved theorems, including the three public
endpoints `S_hasFDerivAt`, `Sw_hasFDerivAt`, and `Sy_hasFDerivAt`.
Writing \(e=\mathrm{arc}(t)\) and \(e'=\mathrm{arcFirst}(t)\), their
three coordinate rows are exactly

\[
\begin{aligned}
D_{q,t,y}S&=(S_we,\ S_we'q,\ S_y),\\
D_{q,t,y}S_w&=(S_{ww}e,\ S_{ww}e'q,\ S_{wy}),\\
D_{q,t,y}S_y&=(S_{wy}e,\ S_{wy}e'q,\ S_{yy}).
\end{aligned}
\]

The functions differentiated in these statements are directly the
`ThetaNewtonFormulas.actualJet` fields. Their only hypotheses are
\(|q\,\mathrm{arc}(t)|<3/10\) and \(|y|<2\). The base coordinates
live in `Fin 3 → ℝ` with its usual supremum norm, matching the validated
Newton infrastructure.

This completes the infinite-series and parameter chain-rule steps.
The squared-value differential algebra, the residual's explicit matrix
Jacobian, and the validated root assembly are separate modules owned by
the other collaborators. These derivative theorems alone do not assert
existence of a critical triple.
