# Manuscript repairs and final re-audit — 26 November 2026

**Verdict: all findings in the preceding manuscript audit are resolved. No
remaining mathematical gap or mismatch with the cited Lean arguments was
identified in this re-audit. The revised manuscript is ready for submission
within the scope of this review.**

The delivered artifact is [`manuscript/main.pdf`](../manuscript/main.pdf),
rebuilt from the revised LaTeX sources. It has 91 pages. The accompanying
[JSON evidence](manuscript_final_reaudit_20261126.json) records the source
digests, build results and independent computation checks.

This is an assisting-agent source and mathematical review, not an independent
human referee report. It rechecks the repairs and their applications against
the existing formal proofs, repeats source-integrity and exact-algebra checks,
and inspects the rebuilt PDF. The broader dependency review is recorded in
the [preceding audit](manuscript_final_audit_20261126.md), which reviewed
`5816810`. No Lean files were changed. No fresh full Lean compilation was
performed; the present imported sources match the completed kernel-build
record exactly. A clean rebuild on a second machine remains a separate
reproducibility check and is not claimed here.

## Required findings: all resolved

| Finding | Repair and recheck |
| --- | --- |
| 1. Shifted circle normalization | `s02_problem.tex` includes the angular factor `exp(-i n theta)`, and `s05_plateau.tex` recalls it explicitly. Its Fourier coefficients and unchanged norm agree with `MixedFourier.boundary` and `coeff_boundary`. An independent symbolic polynomial check confirms the identity. |
| 2. Attenuation hypotheses | Proposition `s06:prop-margin` now states the real model factors, unit pivot factor, attenuated transport identity and unit known amplitudes. Rows and numerator are built from those model factors. Its proof writes out unknown-column cancellation and known-column contributions. The peak and drop applications explicitly supply the conditions from `LocalKnotsDuality.attenuated_margin_nonpos`, `PeakModelTransport`, and `DropModelTransport`. |
| 3. Fractional-power rounding | `s06_duality.tex` gives the complete directed-root recursion and its inductive upper-bound proof. `s11_certificates.tex` now describes downward truncation of the fractional exponent, with the exact integer-power factor handled separately. This matches `SurrogateSBoxRoots.rootPow`, `rootPow_spec`, and `rpow_le_floor_mul`. |
| 4. Logarithm computation | The unused logarithm series was removed. Both accounts now use twelve directed upper square roots of the reciprocal, followed by `log y <= y-1`, exactly as `rootChain`, `logUp_spec`, and `SurrogateSBox9Factor.abs_log_le`. |
| 5. Nonzero maximal terms | Plateau maximality requires a nonzero coefficient; an arithmetic double knot requires a positive tied term. The extraction proof establishes `C>0` and `2<C^2<3` using a two-knot run and Bessel, so the asserted radius is strictly between zero and one. This is consistent with `Tomar.Events.IsMax` and `LongArithmeticRuns`. |
| 6. Reflected truncation | The Taylor cutoff uses cap approximation only at the two capped radii. Retention of the last maximal coefficient separately preserves maximality at the third radius, with no cap assumed there. This matches `MixedPlateauLength.reversed_plateau_bound`. |

## Smaller findings: all resolved

| Finding | Repair and recheck |
| --- | --- |
| Independently rounded Fourier monomials | The 64-point sample is explicitly `omega_0/3 + omega_k + omega_(2k) + omega_(3k)/3`, with subscripts modulo 64 and `omega_0=1`. The general sample is a sum using a certified root at each monomial frequency, as in `SurrogateNormsRationalGrid.sampleFromRoots`. The generic error allowance uses the sum of component error bounds, matching the actual rational checker. |
| Integrality of cyclic orders | The peak argument now gives order at least `10/3>3`, then uses integrality to conclude at least four. |
| A1 coefficient range | The displayed outward coefficient bound is restricted to `n>=2`; the known coefficient at `n=1` is not subjected to it. |
| First backward-anchor index | Forward transport remains valid for `k>=1`; the backward anchor and four-coefficient Bessel estimate are stated for `k>=2`. The domains of `x_k` and `y_k` are explicit. |
| Division by vanishing coefficients | Three-knot transport is derived directly by multiplying with the positive maximum-term normalizations. It never divides by a non-anchor coefficient. The basic maximality and Bessel lemma is stated for nonzero entire functions, covering its polynomial applications. |
| Appendix section numbers | Every mathematical-section heading in the Lean map uses existing cross-reference labels. The plateau block correctly covers Sections 5–6, and the Fourier block is Section 7. All 113 declaration/file pairs still pass the lexical existence check. |

The re-audit also checked the negative exponents that occur in the fractional
monomial second derivatives. The exposition now explicitly follows
`SurrogateSBox9Factor.rpow_sub_two_le`: when the lower exponent is below two,
bound the nonnegative power at the lower base endpoint and divide by its
exact square. This avoids applying the nonnegative-exponent recursion outside
its domain.

Historical status material is clearly marked as superseded in `README.md`,
`HANDOFF.md`, and `notes/formal_status.md`. The reproduction script's stale
opening docstring is corrected; its implementation is unchanged. The
[verification-record index](verification_records.md) and `logs/README.md`
identify the completed run and the older incomplete logs. Raw historical logs
and the preceding audit findings remain unaltered.

## Verification performed

- **Preservation:** all 15,719 Lean source files present in the checkout,
  including dependency and untracked sources, retain their pre-repair hashes.
  `manuscript/main.tex`, `preamble.tex`, and `bibliography.tex` are unchanged.
  Every original manuscript label and every citation sequence is preserved.
  No inline `\\lean{...}` or `leanremark` occurs in the mathematical files
  `s02` through `s10`.
- **Completed proof record:** all 5,816 modules in the aggregate local import
  closure match `notes/build_verification.json`, recorded at
  `2026-11-26T12:18:31.313272+00:00`. It reports 447,281 audited theorem
  declarations and the full sharp target proved. The exact target and final
  theorem were reread. The imported-source scan, after removing comments and
  strings, found no `sorry`, `admit`, `axiom`, `native_decide`, `skipKernelTC`,
  `implemented_by`, or `unsafe` token.
- **Dependencies and original sources:** all nine dependency HEADs match the
  lock file and have clean tracked trees. All eleven original source files
  match their manifest in both preserved copies. HHKK and Tomar attribution
  is retained.
- **Independent exact computations:** thirteen symbolic identities passed,
  including shifted normalization, all three pivot cancellations, the unit
  anchor contribution, square-root loss factorizations, the relation-free
  ratio identity, the two-edge quintic and its two decompositions, the phase
  synchronization square and the extra-norm Hessian. Thirty exact rational
  power comparisons and five twelve-root reciprocal chains passed, with
  200 directed-root inequalities checked. These computations supplement the
  source review and introduce no premise into the formal theorem.
- **PDF:** two final `pdflatex -interaction=nonstopmode -halt-on-error` passes
  succeeded, with zero LaTeX errors, undefined references, undefined citations
  or overfull horizontal boxes. All 91 pages were rendered and inspected in
  contact sheets; the title pages and eleven pages containing changed formulas,
  hypotheses and index entries were inspected at larger resolution. No
  clipping, overlap or unreadable formula was found.

The unchanged title-page layout still emits one 1.21187pt overfull vertical-box
warning; direct visual inspection shows no clipping or overlap. This is a
nonblocking typesetting diagnostic, not an unresolved mathematical finding.
No proof was shortened to alter pagination.

The PDF was copied from the checked build to `manuscript/main.pdf`, and their
SHA-256 digests agree. The changes are committed locally only. Nothing was
pushed or submitted.
