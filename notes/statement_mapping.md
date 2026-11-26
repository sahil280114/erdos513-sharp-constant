# Mapping to the original mathematical problem

Updated 26 November 2026. The full proposition is proved by
`Erdos513.sharpMaximumTermTheorem` in `lean/Erdos513/SharpMaximumTerm.lean`.
This supersedes the earlier lower-bound-only status. The statement is proposed
for prize review; it is not represented as a maintainer-approved reference.

## Original question and the exact objects

[Erdős Problem 513](https://www.erdosproblems.com/513) asks for the supremum,
over transcendental entire functions, of the limit inferior as the positive
radius tends to infinity of the maximum term divided by the maximum modulus.
The original source is Erdős, *Some unsolved problems* (1961), p.249; the same
quantity is recorded as [optimization constant 51a](https://github.com/teorth/optimizationproblems/blob/main/constants/51a.md).

| Mathematical object | Lean declaration | Correspondence |
| --- | --- | --- |
| Taylor coefficient `a_n` | `Mt51a.coeff f n` | `iteratedDeriv n f 0 / n!`, over the complex numbers |
| Maximum term `μ(r,f)` | `Mt51a.maxTerm f r` | Real supremum over all natural indices of `‖a_n‖ * r^n` |
| Maximum modulus `M(r,f)` | `Mt51a.maxModulus f r` | Real supremum of the norms on the actual complex sphere of radius `r` centered at zero |
| Transcendental entire function | `Mt51a.IsTranscendentalEntire f` | Complex differentiability everywhere and, for every complex polynomial, disagreement with its evaluation at some point |
| Individual limiting ratio | `Erdos513.Analytic.lowerRatio f` | Real `Filter.liminf` of `μ/M` along `atTop` on the real radius |
| Constant `B` | `Mt51a.B` | Real supremum of those individual limit inferiors over the subtype of all transcendental entire functions |

The foundational definitions are in `lean/Erdos513/Tomar/Statement.lean`,
retaining Tejasvi Singh Tomar's attribution. The supremum is **outside** the
limit inferior. No bounded-degree, finite-radius or theta-family restriction
is imposed on the class defining `B`.

## Why the totalized real definitions have their intended meaning

For `r > 0`, `Mt51a.coeff_eq_cauchyPowerSeries` identifies the coefficients
with the analytic Taylor expansion. `Mt51a.exists_isMax` and
`Mt51a.maxTerm_eq_of_isMax` show that the supremum of the terms is attained
when a coefficient is nonzero. The term bound follows from Cauchy's estimate.
Continuity on the compact complex sphere bounds the set defining `M`.

`Mt51a.maxModulus_pos`, `Erdos513.Analytic.maxTerm_pos` and
`Erdos513.Analytic.ratio_eventually_mem_Ioc` prove that for every admissible
function the ratio is in `(0,1]` at every positive radius. Thus its real limit
inferior is bounded and is unaffected by the values at nonpositive radii.
`Analytic.exp_isTranscendentalEntire` proves that the function class is nonempty;
`lowerRatio_nonneg`, `lowerRatio_le_one`, `lowerRatio_le_B` and `B_le_one`
justify the real supremum and show `0 ≤ B ≤ 1`. Neither an empty supremum nor
an unbounded real limit is being used to obtain the conclusion.

HHKK also describe the quantity using the reciprocal of the extended-real
limit superior of `M/μ`, with reciprocal of infinity equal to zero. The
manuscript's Lemma 2.4 explains the mathematical equivalence by the decreasing
homeomorphism `u ↦ 1/u` between `[0,1]` and `[1,∞]`. The formal proof uses the
original bounded ratio directly; it does not claim a separate Lean theorem
about that extended-real reformulation.

## Every conjunct of the sharp target

`Erdos513.Target.SharpMaximumTermTheorem`, in `lean/Erdos513/Target.lean`, is
the complete assertion of [HHKK, Theorem 1.1](https://hexagonmath.org/2611.00583v1),
and of Theorem 2.7 in the accompanying manuscript:

1. A real triple `(q,t,y)` lies in the exact rational box
   `[0.28010,0.28040] × [0.43450,0.43472] × [0.633,0.643]`.
2. It satisfies the three critical equations for the original infinite-series
   function `R(q,t,y) = Theta.squaredValue q t y`: `R_y = 0`,
   `R(q,t,1) = R(q,t,y)` and `R_q(q,t,1) R_t(q,t,y) = R_t(q,t,1) R_q(q,t,y)`.
3. Every other real triple in that same full box satisfying those equations
   equals it coordinatewise. Uniqueness is in the stated box, not throughout
   all parameter space or among all extremizing entire functions.
4. The number `A = Theta.activeNorm q t = sqrt(R(q,t,1))` satisfies the strict
   rational enclosure `1.70917142 < A < 1.70917143`.
5. The original function supremum satisfies `Mt51a.B = A⁻¹`.
6. The actual infinite-series function `Theta.entire q t` is transcendental
   entire and its original maximum-term ratio has limit inferior exactly `A⁻¹`.

`Theta.triangular n = n(n+1)/2`, `Theta.arc t = (t²-1+2it)/(1+t²)`, and
`Theta.oddCosine` implements the paper's `S_n` recurrence. The coefficients
of `Theta.entire` are `q^(n(n+1)/2) * (arc t)^(n(n-1)/2)`.
`Theta.coeff_entire` and `Theta.isTranscendentalEntire_entire` verify the
analytic interpretation. `ThetaCriticalAttainer.bilateralNorm_eq_activeNorm`
shows that the active value is the full bilateral circle norm at a critical
triple, rather than merely one sample of that norm.

The derivative symbols in the target are genuine `deriv` operations on the
infinite `Theta.squaredValue`, not finite truncations or free derivative data.
`ThetaNewtonAnalytic.squaredValue_q_hasDerivAt`,
`squaredValue_t_hasDerivAt` and `squaredValue_y_hasDerivAt` prove the derivative
identities on a domain containing the parameter box and `y=1`. The formal
statement does not exploit the default zero value of `deriv` for a
nondifferentiable function. `ThetaRoot.criticalPoint_unique` extends the
uniqueness argument from the small Newton construction to the full stated box.

## How the universal bound is discharged

The final theorem has no hypotheses. It instantiates the earlier conditional
assembly with the proved peak, drop and reversed rise-flat exclusions and the
proved arithmetic test comparison. `FinalAssembly.lowerRatio_le_inv_activeNorm`
starts with an **arbitrary** transcendental entire function. A violation of the
proposed bound produces an eventual strict cap through
`StrictCapKnots.exists_eventual_cap`, then a cofinal knot sequence. The verified
gap and localization arguments contradict the sharp bilateral comparison.
`Analytic.B_le_of_lowerRatio_le` lifts that universal result to `B ≤ A⁻¹`;
`ThetaRoot.exists_critical_triple_with_entire` supplies the reverse inequality
and the attainer. The result is the exact equality, not only a numerical bound.

See `notes/submission_statement_review_20261126.md` for the source-review scope
and `notes/verification_records.md` for the completed build evidence and its
limitations. The recorded full theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`.

## Separate Formal Conjectures formulation

`references/formal_conjectures_513.lean.txt` is a non-imported reference. It uses
the algebraic predicate `Transcendental ℂ[X] f`, a norm-inside-the-term expression
and a subtype-indexed circle supremum. This project has **not** proved a Lean
bridge from that exact external statement to its own definitions or filled
the external placeholder theorem. We do not claim otherwise.

The mathematical entire/nonpolynomial formulation above is submitted explicitly
for statement-correspondence review. The current prize template permits a
proposed statement; acceptance of this correspondence remains the organizers'
decision. If they require an adapter to a specific external reference, that
additional obligation must be proved and checked before asserting it is met.
