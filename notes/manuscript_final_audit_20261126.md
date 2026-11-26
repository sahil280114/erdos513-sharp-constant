# Independent manuscript audit — 26 November 2026

Reviewed revision: `5816810` on `continuation/upper-bound`.

**Verdict: the current manuscript needs corrections before submission.** The audit found a false normalization identity, omitted hypotheses in two proof passages, and descriptions of certificate arithmetic that do not match the verified implementation. These are local manuscript repairs; none of the findings establishes a failure of `Erdos513.sharpMaximumTermTheorem` or requires a new mathematical idea. The manuscript and Lean sources were left unchanged so that the findings refer to an identifiable reviewed version.

This was a fresh source and mathematical review by the assisting agent, not a separate human referee report. It included reading the mathematical exposition, tracing the main formal dependencies and altered proof routes, exact algebra checks, a fresh LaTeX build, and comparison with the completed verification record. It did **not** include a fresh full Lean compilation: this checkout has no project build products. The evidence for the completed kernel build is the recorded run, tied to the present sources by fresh SHA-256 comparisons.

## Corrections required before submission

### 1. P1 — The normalized circle profile is missing its angular monomial

Location: [s02_problem.tex:142](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/manuscript/sections/s02_problem.tex:142).

The displayed equality

\[
\frac{f(r_ke^{i\theta})}{a_{n_{k-1}}r_k^{n_{k-1}}}
=\sum_j h_k(j)e^{ij\theta}
\]

is false with the stated shifted coefficients. The right side is the left side multiplied by `exp(-i n_{k-1} theta)`. For example, with `f(z)=z+z²`, `r=1`, and lower tied index `1`, the two expressions are `exp(i theta)+exp(2i theta)` and `1+exp(i theta)`.

Repair: define

\[
H_k(\theta)=e^{-in_{k-1}\theta}
\frac{f(r_ke^{i\theta})}{a_{n_{k-1}}r_k^{n_{k-1}}}.
\]

This preserves the norm and makes the Fourier coefficients, transport identities and pairings correct. The formal definition already has the factor: [MixedFourier.lean:83](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/lean/Erdos513/MixedFourier.lean:83), with `coeff_boundary` at line 90. The later three-knot normalization also includes it. Clarify the recalled normalization in `s05_plateau.tex` consistently.

### 2. P1 — The attenuation extension omits the transport and anchor hypotheses

Location: [s06_duality.tex:147](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/manuscript/sections/s06_duality.tex:147), proposition `s06:prop-margin` and its proof.

The unattenuated proof cancels an unknown column because `c_l=g_l alpha` and `sum_l conjugate(t_l) g_l=0`. Arbitrary knot-dependent factors `s_{i,l}` destroy this cancellation if the same transport factors and tests are retained. They can also destroy the unit anchor amplitude. The sentence claiming the same result after arbitrary attenuation does not state the additional conditions required by the formal theorem.

For a concrete cancellation check, take `g=(1,1/2,1/4)`, amplitude `1`, test column `t=(-1/2,1,0)`, and attenuation `s=(1,0,0)`. The original pairing is zero; the attenuated pairing is `-1/2`.

Repair: state the general model version explicitly. For each column choose a pivot, real model factors `g_l` with `g_pivot=1`, and amplitude `alpha` such that

\[
s_{i,l}c_l(j)=g_l(j)\alpha_j.
\]

Require `alpha_j=phi_j` with `|phi_j|=1` on every known column, and rebuild the tests and numerator using these model factors. Sum the attenuated single-knot duality inequalities; unknown columns then cancel and known columns give the stated numerator. The artificial ceilings in the peak and drop applications supply these hypotheses, so this repair does not require changing either application.

The exact formal conditions are `hpivot`, `hphase`, `hknown` and `hmodel` in [LocalKnotsDuality.lean:233](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/lean/Erdos513/LocalKnotsDuality.lean:233). `PeakModelTransport.model_transport` and `DropModelTransport.model_transport`, together with their anchor lemmas, discharge them. The finding concerns the justification of the extension; the already-proved unattenuated margin inequality is unaffected.

### 3. P2 — The fractional-power rounding direction is reversed

Location: [s11_certificates.tex:329](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/manuscript/sections/s11_certificates.tex:329).

The manuscript says an upper bound for a fractional power is obtained by truncating the fractional exponent **upward** to twelve binary digits. For `0<x<1`, increasing the exponent decreases `x^e`; that direction does not justify an upper bound. For instance, `x=1/4`, `e=1/3`, and the upward twelve-bit approximation `1366/4096` give a strictly smaller exact power.

Repair: describe the actual recursive algorithm: retain the first twelve binary digits, discard the nonnegative remaining exponent, and use directed upper square roots for the retained factors. Discarding the remainder rounds the exponent downward and therefore increases the power; directed upper roots preserve the upper bound. Handle the integer part separately where appropriate. The actual algorithm and its upper-bound theorem are [SurrogateSBoxRoots.lean:24](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/lean/Erdos513/SurrogateSBoxRoots.lean:24) and `rootPow_spec` at line 61.

### 4. P2 — The logarithm algorithm in the mathematical prose is not the verified one

Location: [s06_duality.tex:651](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/manuscript/sections/s06_duality.tex:651).

This paragraph describes a six-term logarithm series with a rational tail. The production proof instead uses twelve directed square roots and `log y <= y-1`. The series itself is a valid upper bound on the stated domain, but it is not the calculation used to certify these allowances. The manuscript currently gives two incompatible accounts: `s11_certificates.tex:327` correctly describes the root-chain method.

Repair: replace the series account with the verified construction. Starting from `x^{-1}`, take twelve directed upper square roots to obtain `rho >= x^{-1/4096}`. Then

\[
-\log x=4096\log(x^{-1/4096})\le4096(\rho-1).
\]

See [SurrogateSBoxRoots.lean:35](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/lean/Erdos513/SurrogateSBoxRoots.lean:35), `logUp_spec` at line 143, and the use of `logUp 12` in `SurrogateSBox9Factor.lean:112`. This is required by Revision 2's instruction to present the verified route only.

### 5. P2 — A local definition drops the nonzero condition and admits the zero function

Locations: [s09_arith.tex:96](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/manuscript/sections/s09_arith.tex:96), the extraction proposition at line 134, and the redefinition of maximality in [s05_plateau.tex:16](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/manuscript/sections/s05_plateau.tex:16).

Section 2 correctly requires a maximal coefficient to be nonzero. The arithmetic-run subsection instead defines a double knot solely by equality of the two terms to `mu`. With `f=0`, every radius and pair of indices satisfies that definition, and every run satisfies `M <= C mu`, including `C=0`. The assertion immediately afterward that the coefficients are nonzero is then false, the second ratios divide by zero, and the extraction proposition cannot have its stated conclusion with cap zero.

Repair: define a double knot by two maximal indices in the Section 2 sense, or explicitly require the common tied term to be positive. Restore the nonzero condition in the plateau subsection's recalled definition as well. With genuine runs, a run with at least two knots supplies at least three nonzero coefficients; Bessel at a knot gives `C²>2`, so the asserted positive radius `sqrt(C²-2)` is legitimate.

The formalization excludes this degeneracy: [Tomar/Events.lean:29](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/lean/Erdos513/Tomar/Events.lean:29) defines `IsMax` with `coeff f k != 0`, and `LongArithmeticRuns.exists_bilateral_of_arithmetic_runs` requires `IsMax` at every knot. The main theorem's transcendental hypothesis also excludes the zero function; this is a local statement mismatch.

### 6. P2 — The reversed plateau proof invokes truncation with an unavailable third cap

Location: [s04_reduction.tex:257](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/manuscript/sections/s04_reduction.tex:257), corollary `s04:cor-plateau`.

The corollary assumes caps only at `t=r_{k-1}` and `r=r_k`, but invokes the truncation lemma for the three radii `t,r,s` with the same cap. No cap at `s=r_{k+1}` is assumed. The conclusion only needs caps at `t,r`, so this is repairable without strengthening the statement.

Repair: choose the Taylor cutoff large enough for cap approximation at **t and r only**, and separately require `m>N+P+D`. Retaining that coefficient preserves its maximality at `s`: deleting other coefficients cannot increase the maximum, and the retained maximal term attains the original maximum. Continue with reflection as written.

This is exactly [MixedPlateauLength.lean:18](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/lean/Erdos513/MixedPlateauLength.lean:18): lines 29–31 approximate only the two capped radii, and line 39 preserves maximality at `s`. The corresponding explanation later in `s05_plateau.tex` already follows this route.

## Additional corrections and clarifications

These are smaller than the six findings above, but should be addressed in the same revision.

1. **Specify the rational grid sample, rather than suggesting powers of one approximate root.** In [s05_plateau.tex:509](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/manuscript/sections/s05_plateau.tex:509), explicitly define the first-component sample as `omega_0/3 + omega_k + omega_{2k} + omega_{3k}/3`, with indices modulo 64. The claimed coefficient-sum error is valid because each Fourier monomial uses its own certified root. It is not a consequence of evaluating the cubic at `omega_k`: errors in powers then accumulate with their degrees. The formal definition is [SurrogateNormsRationalGrid.lean:133](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/lean/Erdos513/SurrogateNormsRationalGrid.lean:133), used in `MixedSeparatedCertificateSound.lean`. Apply the same clarification to the generic sample description in `s06_duality.tex`. This is an ambiguity to remove, not evidence that the actual certificate uses an invalid error bound.
2. **Use integrality in the order bound.** [s07_peak.tex:488](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/manuscript/sections/s07_peak.tex:488) writes `ord(o_H v_0) >= o_G/3 >= 4`, although `10/3<4` and `11/3<4`. Replace the last step by `ord(o_H v_0) >= o_G/3 >= 10/3 > 3`, hence the integer order is at least four. The conclusion is correct.
3. **Restrict the A1 coefficient estimate to n>=2.** [s09_arith.tex:452](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/manuscript/sections/s09_arith.tex:452) displays `|b_n| <= rho P^{floor((n-1)^2/4)}` without this restriction. It fails at `n=1`, where `|b_1|=1` but `rho<=sqrt(0.9241)<1`. The subsequent sum correctly starts at two; add the range to the display.
4. **Correct the first index for the backward anchor.** [s04_reduction.tex:124](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/manuscript/sections/s04_reduction.tex:124) allows `k>=1` for the whole coefficient-transport lemma, but its backward-anchor and four-term Bessel conclusions use `d_{k-1}`, `r_{k-1}`, and `A_{k-1}`, which are not defined at `k=1` in this indexing. Keep the forward transport identity for `k>=1`, and state the backward-anchor/Bessel assertions for `k>=2`.
5. **Avoid dividing by possibly zero non-anchor coefficients.** [s06_duality.tex:56](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/manuscript/sections/s06_duality.tex:56) proves transport by writing `c_1(j)/c_0(j)` and `c_2(j)/c_1(j)` for arbitrary `j`. These coefficients may vanish. Derive the multiplicative identities directly from the nonzero maximum-term normalizations, as `ThreeKnotProfiles.same_anchor_transport` does; the asserted transport identities themselves are correct. Also, Bessel/basic maximality results used for polynomials should be stated for nonzero entire functions where their proofs already work, rather than only for transcendental ones.
6. **Fix the appendix's hard-coded section numbers.** [a1_leanmap.tex:99](/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean/manuscript/sections/a1_leanmap.tex:99) labels Fourier comparisons as Section 6; the PDF has them in Section 7 because `s05_plateau.tex` contains two sections. Subsequent headings are likewise off by one. Use `\ref` to existing labels; the plateau/increasing-gap block covers Sections 5–6. All 113 listed declaration/file pairs passed a lexical existence check.

## What the audit supports

- **Formal target and semantics.** `SharpMaximumTerm.lean` proves the exact constant `Target.SharpMaximumTermTheorem`. Inspection of `Target.lean`, `Theta.lean` and `Tomar/Statement.lean` confirms that it asserts the critical triple and its uniqueness in the box, the stated norm enclosure, the original supremum of limit inferiors of `mu/M`, and an actual transcendental entire attainer. The final assembly supplies the universal upper bound; it is not merely a numerical lower-bound theorem or a conditional target.
- **No circular uniqueness argument found.** The spectral comparison is formulated for an arbitrary critical triple in the box. `UniformBaseCap` obtains the amplitude bound from the explicit rational reference curvature, independently of uniqueness. Period-one rigidity then identifies two critical curvatures, and angular strict monotonicity identifies the remaining parameter. The manuscript's intended dependency order matches these sources.
- **Main proof routes inspected.** The exposed-knot reduction, reflected plateau estimate, mixed-test telescoping, corrected same-sign residue classification, relation-free and two-edge cyclic estimates, weighted-tail argument, drop exclusion, Fejer/compact bilateral extraction, virtual-radius localization, phase synchronization, adjacent-pair disk, periodic closing, ordered-product remainder estimates and spectral coercivity fit the formal dependency chain. The findings above are the explicit discrepancies identified in that review.
- **Current project sources match the completed build.** All 5,816 files in the aggregate local import closure have exactly the SHA-256 hashes in `notes/build_verification.json` (recorded UTC time `2026-11-26T12:18:31.313272+00:00`). There are no missing or additional files in that closure relative to the record. Its recorded audit count is 447,281 theorem declarations, with the full target marked proved.
- **Fresh source scan.** After removal of comments and strings, the imported project sources contain none of the scanned tokens `sorry`, `admit`, `axiom`, `native_decide`, `skipKernelTC`, `implemented_by`, or `unsafe`. This source scan supplements the recorded axiom audit; it is not a replacement for kernel checking.
- **Build evidence reconciled.** `notes/push_20261125/verify_milestone4.log` records the successful final verifier run, and `notes/continuation_axioms.txt` records the final theorem's axioms as `propext`, `Classical.choice`, `Quot.sound`. `logs/project_axioms.log`, `notes/project_axioms.txt`, and some historical status notes describe earlier incomplete states. They must not be mistaken for the final run. The reproduction script's opening docstring is also stale, although its implementation checks the completed theorem. Label or update these historical records before packaging a submission.
- **Dependencies and attribution.** All nine local dependency HEADs match the lock file. Each of the eleven original source files matches its manifest in both preserved copies. The manuscript credits HHKK for the theorem, constant, family and strategy, and credits Tomar for reused formal foundations. No attribution was changed by this audit.
- **Independent exact computations.** Symbolic rational checks passed for the cubic and quintic square-root factorizations, the relation-free moment identity, the two-edge homogeneous quintic and both nonnegative decompositions, the phase-synchronization square, and the extra two-component norm's Hessian factorization. Exact rational comparisons give the phase-synchronization surplus `0.003187961856... > 0.00318` and the mean-test margins `0.024721260953... > 0.024721` and `0.064883403256... > 0.064883`. Enumeration reproduces 192 eligible arithmetic cubes and 333 vertices. These checks introduce no numerical premise into the theorem.
- **Fresh manuscript build.** Two `pdflatex -interaction=nonstopmode -halt-on-error` passes succeeded in `manuscript/build/final_audit/`: 90 pages, no LaTeX errors or undefined references. One 1.21187pt overfull vertical box remains in the front matter; there are no overfull horizontal boxes. The mathematical source files `s02` through `s10` contain no inline `\lean{...}` or `leanremark` blocks. The existing delivered PDF was not replaced.

## Submission decision

The formal proof has strong existing kernel-build evidence tied to the present source tree. This audit found no new unresolved theorem-level obstruction. Nevertheless, a manuscript containing the identities and missing conditions listed above should not be submitted as a faithful, complete exposition of that proof.

Apply the six required corrections and the smaller clarifications, preserve the current labels and attribution, then repeat the manuscript/source comparison and two-pass build. An independent clean Lean rebuild on a second machine remains a distinct reproducibility check; it was not performed in this audit and should not be represented as having been performed.
