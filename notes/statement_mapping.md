# Mapping to the original mathematical problem

The custom target states the mathematical maximum-term problem directly. It
does not replace the entire function by a finite polynomial or replace the limit
inferior by a finite radius calculation.

## Objects

| Mathematical object | Lean declaration | Semantic checks |
| --- | --- | --- |
| Taylor coefficient `a_n` | `Mt51a.coeff f n` | Iterated derivative at zero divided by `n!`; the Cauchy and power-series identities are proved. |
| Maximum term `μ(r,f)` | `Mt51a.maxTerm f r` | Supremum of `‖a_n‖ r^n`; for an entire nonzero function and `r>0`, a maximal index exists. |
| Maximum modulus `M(r,f)` | `Mt51a.maxModulus f r` | Supremum of the norm over the actual complex circle; continuity and compactness justify its bounds. |
| Transcendental entire function | `Mt51a.IsTranscendentalEntire f` | Complex differentiability everywhere and disagreement with every complex polynomial function. |
| Individual extremal value | `Erdos513.Analytic.lowerRatio f` | Real limit inferior of the actual bounded quotient `μ/M` at positive infinity. |
| Constant `B` | `Mt51a.B` | Supremum of the individual values over transcendental entire functions. |

`AnalyticBasic.lean` proves positivity of both denominator quantities for positive
radii, eventual membership of the ratio in `(0,1]`, existence of an admissible
function, and `0≤B≤1`. These results exclude the inappropriate default behavior
of conditionally complete real suprema or limits on unbounded inputs.

The original manuscript also uses the reciprocal of an extended-real limit
superior of `M/μ`, allowing the value infinity. This project works directly with
the bounded ratio in the problem's definition. It never silently substitutes an
unbounded real `limsup (M/μ)` for the extended-real quantity.

## Exact sharp target

`Erdos513.Target.SharpMaximumTermTheorem` is the complete target proposition. It
asserts existence and uniqueness of the minimizer equations in the paper's
rational parameter box, its rigorous norm interval, the reciprocal equality for
`B`, and attainment by the actual theta-family entire function.

The full proposition is currently **unproved**. `ThetaRoot.lean` now proves
all its critical-root, uniqueness, numerical enclosure and entire-function
limit-inferior conclusions. Its derivatives are genuine derivatives of the
original infinite series, and its root exists by a kernel-checked quantitative
Newton/Banach proof. The remaining target conclusion is the reciprocal equality
for `B`: the direction `1/A ≤ B` is proved, while `B ≤ 1/A` still requires the
global gap exclusions, bilateral construction and localization.

## Formal Conjectures reference

The external Formal Conjectures statement is preserved as a non-imported text
reference. Its predicate `Transcendental ℂ[X] f` uses an algebraic transcendence
interface. This project has not proved a Lean equivalence between that predicate
and its explicit entire/nonpolynomial definition. Accordingly, it does not claim
to have filled the external file's placeholder theorem. The custom target's
definitions, complete statement and intended mathematical mapping are explicit.

## What the current endpoint proves

`Erdos513.NumericalLowerBound.B_gt_rational` concerns this actual `B`. The supplied
function realizes a limit inferior strictly larger than
`100000000 / 170917143`. The endpoint is unconditional and has standard kernel
axioms only. It is a lower bound, with the source construction and number
attributed to the original mathematical authors. The missing upper bound is
needed to determine the exact optimum.

The stronger endpoint `ThetaRoot.exists_critical_triple_with_entire` specifies
the unique exact critical parameters and an actual entire function with limit
inferior exactly `1/A`, with both strict rational bounds on `A`. It still does
not identify that function as globally optimal among all entire functions.
