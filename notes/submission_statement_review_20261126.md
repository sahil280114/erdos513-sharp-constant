# Source review of the submission statement

Date: 26 November 2026. Reviewer: an AI review agent in the publication-preparation
workflow. This is a fresh review of the statement, its definitions and assembly
against the source mathematics. It is **not** an independent human review,
an organizer decision, a fresh Lean compilation or a full re-audit of every
mathematical lemma.

## Conclusion

No statement-level gap or scope restriction was found between
`Erdos513.Target.SharpMaximumTermTheorem` and HHKK Theorem 1.1/the original
maximum-term problem. The final declaration
`Erdos513.sharpMaximumTermTheorem` has that exact type and no hypotheses.
Its source assembly discharges the intermediate conditional exclusions and
provides the universal upper bound, exact value and actual entire-function
attainment. The separate Formal Conjectures wrapper remains unproved; that
is an expressly disclosed difference in formal interfaces.

## Sources inspected

- Original mathematical statement in `references/original/source/main.tex`,
  Theorem 1.1, and the separately marked derivative
  `correction/main_corrected.tex`.
- `manuscript/sections/s02_problem.tex`, including the exact statement and the
  reciprocal-limit equivalence. The built auxiliary record identifies Theorem
  2.7 on printed p.7 and Lemma 2.4 on printed p.6.
- `lean/Erdos513/Tomar/Statement.lean`, `Cauchy.lean`, `Dual.lean`,
  `Events.lean`, `Corollaries.lean` and `AnalyticBasic.lean`.
- `Target.lean`, `Theta.lean`, `ThetaAnalytic.lean`,
  `ThetaNewtonAnalytic.lean`, `ThetaJointAnalytic.lean`,
  `ThetaCriticalAttainer.lean`, `ThetaRoot.lean`, `StrictCapKnots.lean`,
  `FinalAssemblyCore.lean`, `FinalAssembly.lean`, `FinalAssemblyDrop.lean`
  and `SharpMaximumTerm.lean`.
- `AxiomAudit.lean`, `scripts/verify_project.py`, the saved verification report
  and the non-imported Formal Conjectures reference.
- Public problem statement as returned from the original site's
  [bibliographic listing](https://www.erdosproblems.com/search_bib/Er61/yes)
  (direct access to `/513` returned HTTP 403 in this session), the
  [optimization constant record](https://github.com/teorth/optimizationproblems/blob/main/constants/51a.md),
  and [HHKK's versioned preprint record](https://hexagonmath.org/2611.00583v1).

## Checks and reasons

| Question | Observed result |
| --- | --- |
| Are all transcendental entire functions included? | Yes. The subtype defining `Mt51a.B` requires only complex differentiability everywhere and nonpolynomiality. It is not restricted to the theta family, lacunary series, bounded coefficients or finite polynomials. |
| Are the coefficient and circle definitions correct? | `coeff` is the iterated complex derivative divided by the factorial. `maxTerm` takes every natural index, and `maxModulus` takes the actual centered complex sphere. Cauchy coefficient identities, boundedness and maximum-term attainment are proved. |
| Can an empty/unbounded real supremum make the theorem vacuous? | The admissible class contains `Complex.exp`. For an admissible function and positive radius both maxima are positive and the ratio belongs to `(0,1]`. The limit inferiors and their supremum are bounded in `[0,1]`. |
| Is the limiting quantifier correct? | The real radius tends to positive infinity, with `liminf` inside the supremum over functions. Nonpositive-radius values do not affect this filter. The proof does not replace the radius limit with finitely many sampled radii. |
| Is the parameter characterization exact? | The three rational box intervals, recurrence, phase map, series and derivative equations match HHKK Theorem 1.1. The derivative theorems hold on a neighborhood containing the box, including the `y=1` evaluation. |
| Could `deriv` silently evaluate to zero because of nondifferentiability? | The `HasDerivAt` theorems in `ThetaNewtonAnalytic` identify all three genuine derivatives of the infinite series on the required domain. |
| Does uniqueness cover the full stated box? | Yes. `ThetaRoot.criticalPoint_unique` invokes the angular-shape and periodic-rigidity route for arbitrary critical triples in `Target.parameterBox`, not only the smaller Newton box. No global uniqueness of all extremizers is asserted. |
| Does the active norm equal the needed circle norm? | `ThetaCriticalAttainer.bilateralNorm_eq_activeNorm` applies the proved angular maximum theorem for each critical triple in the source box. |
| Is the witness really entire and transcendental? | `Theta.coeff_entire` recovers the stated coefficients; `isTranscendentalEntire_entire` proves the infinite series entire and nonpolynomial for `0<q<1`, implied by the box. |
| Is there an upper bound for arbitrary functions? | `FinalAssembly.lowerRatio_le_inv_activeNorm` takes an arbitrary admissible function, converts a violation into an eventual strict cap and cofinal knot sequence, and contradicts the verified bilateral comparison. |
| Are earlier conditional hypotheses still present at the endpoint? | No. The arithmetic comparison and drop/rise-flat exclusions are instantiated in the assembly; `sharpMaximumTermTheorem` supplies the proved peak exclusion. The resulting declaration has no arguments. |
| Is exact equality obtained? | Yes. The universal upper bound is combined with the witness lower bound, and the original ratio's exact limit inferior is included in the final conjunction. |
| Is the numerical result only a floating-point assumption? | The target uses rational numerators and denominators and strict inequalities. The recorded certificate proofs and axiom audit do not accept an external numerical result as an axiom. |

The statement uses the original bounded quotient directly. HHKK's extended-real
reciprocal-limit language is mathematically equivalent, as explained in the
manuscript. No separate formal equality of those two limit-expression interfaces
is claimed or needed by the endpoint stated here.

## Build evidence cross-check performed during this review

The saved `notes/build_verification.json` reports 5,816 imported local modules,
447,281 audited theorem declarations and the full target proved, at
`2026-11-26T12:18:31.313272+00:00`. Recomputed SHA-256 hashes matched **all**
5,816 listed current source files. The target, proof endpoint and `Mt51a`
statement files also exactly matched completed proof commit
`405289feb53fe7f74d7fdd1d3de09a0008deeb7a`.

`AxiomAudit.lean` checks the transitive axiom dependencies of imported project
theorems, rejects project axiom declarations, and requires the exact final
constant to be a theorem with type `Target.SharpMaximumTermTheorem`.
Its allowlist is `propext`, `Classical.choice`, `Quot.sound`.

These checks establish consistency with the saved successful run. They do not
convert that incremental run into a cold rebuild or an independent-kernel check.
Any fresh reproduction must be reported separately with the version and levels
actually checked.

## Limitations to retain in the submission

1. The statement is proposed for organizer correspondence review; no external
   approval is implied by this review.
2. The Formal Conjectures algebraic-transcendence bridge is not proved. The
   external placeholder file is not imported into the proof.
3. The endpoint proves parameter uniqueness in the given box and exhibits an
   extremizer. It does not classify every extremizer or prove parameter uniqueness
   over all real triples.
4. This statement audit did not independently rebuild every certificate or
   rederive all local inequalities. The scope is the final mathematical interface,
   its safeguards and the checked assembly structure.
5. Priority and attribution relative to other submissions, including PR #5640,
   require separate evidence and organizer review. A statement match does not
   decide either issue.
