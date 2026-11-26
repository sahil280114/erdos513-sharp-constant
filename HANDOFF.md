# Erdős 513 / JSP-000411: Lean formalization handoff

**26 November 2026: the full target is proved.**
`Erdos513.sharpMaximumTermTheorem : Erdos513.Target.SharpMaximumTermTheorem`
(`lean/Erdos513/SharpMaximumTerm.lean`), verified by `scripts/verify_project.py`
for 5,816 modules and 447,281 theorem declarations, axioms only `propext`,
`Classical.choice`, `Quot.sound`. Read [`HANDOVER_NEXT_AGENT.md`](HANDOVER_NEXT_AGENT.md)
first: proof map, trust base, how to reproduce, and what is left. The rest of this
file describes earlier states and is kept as provenance. The original repository
is public and [PR #5641](https://github.com/TheJustinSunPrize/awards/pull/5641)
submits the manuscript and proof for review as of 26 November 2026. No award claim
or organizer acceptance is asserted. See [the verification-record index](notes/verification_records.md)
for the distinction between the completed run and the older logs.

## Historical handoff (superseded)

**Stopped at user's request, 25 November 2026, 17:48 Amsterdam:** Read
[`HANDOVER_NEXT_AGENT.md`](HANDOVER_NEXT_AGENT.md) first for the latest complete
handover, verified commit, unfinished builds, exact current errors, and next
steps. All active task builds were stopped. The full target remains unproved.

**Latest continuation, 25 November 2026:** Branch A is complete.
`ArithmeticLocalizationK.bilateral_cap_ge` proves the sharp comparison for
every capped bounded bilateral model, with no localization premise. All 1,107
K leaves, the cover, and the actual nine-circle interpretation are checked.
The fresh aggregate audit passed for 1,195 modules and 52,691 theorem declarations,
using only `propext`, `Classical.choice`, and `Quot.sound`.
The arithmetic mixed-test analytic transfer is proved; its full 333-vertex
numerical build is still running. S/D local exclusions and final assembly remain
open. The full sharp target is **not proved**. See the newest section of
`notes/continuation_20261125.md` before the older checkpoint details below.

**Earlier continuation, 25 November 2026:** Actual localization is now proved through
A11: `0.228 < ‖w_j‖ < 0.308`, `0.633 < t_j < 0.696`, with the original cap retained.
The separated-residue comparison is integrated, and finite Taylor
reversal now supplies the increasing-case logarithmic length and reciprocal-gap
nonsummability bounds. The original-liminf-to-strict-cap knot construction is
also proved. Read `notes/continuation_20261125.md` for the new endpoints and
verification record. The universal sharp upper bound is **still unproved**.
The detailed checkpoint narrative below is retained as provenance; its A5--A8
and separated-comparison integration obligations have now been discharged.
All A9--A11 covers and their actual analytic applications are also proved.
The next localization obligation is the K adjacent-pair disk; its actual
nine-circle caps, normalized product sectors, uniform tail, and angular
derivative estimates have been proved, but the complete K cover is not yet formal.

**Supplied checkpoint:** 25 November 2026, 03:01 UTC (archived aggregate verification).

**Status:** Partial formalization. The exact lower bound and local comparison are proved; the universal sharp upper bound is not. No prize submission or claim has been sent.

This handoff is intended for a mathematician, Lean developer, or another AI coding agent taking over the existing project. Read it before changing code. The accompanying full ZIP contains the actual source, original paper and tables, correction, independent audit, generated certificates, dependency lock, verification logs, and unfinished work. This Markdown alone is a roadmap, not a substitute for those files.

## 1. Objective and mathematical source

For a transcendental entire function \(f(z)=\sum_{n\ge0}a_nz^n\), define

\[
\mu(r,f)=\max_{n\ge0}|a_n|r^n,\qquad M(r,f)=\max_{|z|=r}|f(z)|,
\]

\[
B=\sup_f\liminf_{r\to\infty}\frac{\mu(r,f)}{M(r,f)}.
\]

The goal is to prove the full sharp value and attainment from **Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer**, *The sharp constant in the Erdős maximum-term problem*, [Hexagon 2611.00583v1](https://hexagonmath.org/2611.00583v1), posted 18 November 2026. Their solution specifies the unique critical parameters in a theta family and gives \(B=1/A_*\), with

\[
1.70917142<A_*<1.70917143,\qquad B\approx0.5850788196745.
\]

The displayed numerical value of B is the paper's claimed sharp answer, supported by our corrected mathematical audit, not a completed sharp Lean endpoint. The family member with reciprocal norm limit inferior is already proved in Lean. What remains is proving that no entire function does better.

- [Erdős Problem 513](https://www.erdosproblems.com/513)
- [Prize catalog, JSP-000411](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0401-0500.md#JSP-000411)
- [Original paper](https://hexagonmath.org/pdf/2611.00583v1), [original TeX and ancillary source](https://hexagonmath.org/src/2611.00583v1)

**Do not start a new proof from scratch.** The current project follows the corrected original argument and already implements the difficult local spectral comparison, root existence, and large parts of the analytic reduction. The remaining work has identifiable interfaces.

## 2. Exact target and proof boundary

`lean/Erdos513/Target.lean` defines `Erdos513.Target.SharpMaximumTermTheorem : Prop`. A proposition definition is not a proof. The target includes:

- A triple `(q,t,y)` in the rational box `[0.28010,0.28040] × [0.43450,0.43472] × [0.633,0.643]` satisfying the three actual critical equations.
- Uniqueness of that triple throughout the box and the strict norm enclosure above.
- The equality `Mt51a.B = (Theta.activeNorm q t)⁻¹`.
- An actual transcendental entire function `Theta.entire q t` whose original ratio has that limit inferior.

The canonical parameter witness is `Erdos513.ThetaRoot.criticalPoint`. Its critical equations, uniqueness, norm interval, transcendence and limit inferior are already theorems. `ThetaRoot.exists_critical_triple_with_entire` proves these conclusions together with the inequality `1/A ≤ B`.

The key missing endpoint is an unconditional proof of

\[
B\le (\operatorname{Theta.activeNorm}(q_*,t_*))^{-1}.
\]

The completed weaker endpoint `Erdos513.NumericalLowerBound.B_gt_rational` proves `100000000 / 170917143 < B`, with a genuine entire function and a genuine limit inferior. This is not the sharp upper bound.

**Statement compatibility still matters.** `Mt51a.B`, `Mt51a.coeff`, `Mt51a.maxTerm`, `Mt51a.maxModulus`, and `Mt51a.IsTranscendentalEntire` are the existing analytic definitions. `notes/statement_mapping.md` explains their semantics. The external Formal Conjectures file is retained as `references/formal_conjectures_513.lean.txt`, but the equivalence of its algebraic transcendence predicate with our entire/nonpolynomial predicate has not been proved in Lean. If the prize requires that exact external statement, prove the adapter and audit its scope. Do not silently substitute a finite-radius inequality, a bounded-degree class, or a different limit expression.

## 3. What is already verified

The supplied archive's aggregate verification record reported the following
at the original checkpoint. The current expanded replay is recorded in
`notes/build_verification.json` and `notes/continuation_20261125.md`.

| Item | Recorded result |
|---|---|
| Lean | 4.34.0, commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b` |
| Mathlib | `5ed2965256430c3649e86755f9576b54eca72435` |
| Local modules in aggregate import closure | 539 |
| Imported project theorem declarations audited | 30,380 |
| Component build | Passed |
| Allowed axioms | `propext`, `Classical.choice`, `Quot.sound` |
| Full sharp target proved | **False** |
| Prize submission sent | **False** |

For the supplied handoff, the original ZIP passed its CRC integrity check and
all 539 source SHA-256 hashes matched that saved audit record. The continuation
keeps all original mathematical Lean sources unchanged and adds aggregate
imports. The table above is the archived verification; the continuation record
describes the fresh replay. The theorem count includes generated certificates
and supporting lemmas; it is not a percentage-complete estimate.

### Completed mathematical modules and where to find them

| Part | Entry point / notes | What is established |
|---|---|---|
| Analytic foundations and exposed indices | `AnalyticBasic.lean`, `ExposedSequence.lean`; `notes/exposed_sequence.md` | Actual maximum term/modulus semantics, no three simultaneous maxima under the strict cap, consecutive exposed-index sequence with cofinal radii |
| Theta-family lower bound | `NumericalLowerBound.lean`; `notes/formal_status.md` | Actual entire transcendental construction, its ratio limit inferior, Section 3 Bernstein and tail bound |
| Critical theta triple | `ThetaRoot.lean`; `notes/theta_root.md`, `notes/theta_newton_certificate.md` | Unconditional existence and uniqueness, actual derivatives, strict norm bounds, attaining family member |
| Corrected cyclic comparison | `Correction.lean`, `CyclicSparseMoments.lean`; `correction/CORRECTION.md` | Refutation and repair of the residue-classification mistake, including sparse cyclic mean bound |
| Plateau bound | `PlateauActualKnots.lean`; `notes/plateau_actual_knots.md` | Actual three-knot theorem at cap `85459/50000`, with scalar and large matrix exclusions proved |
| Discrete gaps and mixed tests | `IncreasingGapReduction.lean`; `notes/mixed_gap_conditional.md` | Fourier transport, cancellation, 224-knot contradiction, conditional eventual-constant-gap and bilateral reduction; **local premises still open** |
| From equal gaps to infinite profiles | `LongArithmeticRuns.lean`, `CurvatureBesselLimit.lean`; `notes/curvature_runs_and_radii.md`, `notes/curvature_fourier_limit.md` | Actual arithmetic projections, compactness, Fejér/Bessel norm transfer, bilateral construction and radial/reflected profiles, including zero curvatures |
| Localization A1–A4 | `ArithmeticLocalizationA4.lean`; `notes/arithmetic_localization_through_a4.md` | Actual capped bilateral models obey `0.10 < ‖w_j‖ < 0.32` and one common phase sector `[0.6,1]` after conjugation |
| Local periodic spectral theorem | `PeriodicComparison.lean`; `notes/periodic_comparison.md` | Actual nonlinear profile comparison, verified infinite spectral matrices and Fourier energy; rigidity and transfer to already localized bilateral models |
| S/D verification infrastructure | `SurrogateNorms.lean`, `SurrogateNormsMeanCertificates`, `SurrogateNormsPhaseCertificates`, `SurrogateNormsSCorner`; `notes/surrogate_parameter_certificates.md` | Actual surrogate integrals, phase and sample errors, quadrature, interpolation, row transport and one complete original S corner; **full tables not proved** |

Unless stated otherwise, the `.lean` paths in this table are under `lean/Erdos513/`. Read the latest aggregate record and exact theorem signatures first. Older individual notes are historical snapshots and may retain obligations subsequently discharged elsewhere.

### The local theorem is already usable

`Erdos513.PeriodicComparison.localized_bilateral_cap_ge` applies when the critical equations and source parameter box hold, the actual bilateral profiles are capped at `C`, and all curvatures satisfy the final localization disk

\[
|w_j-(-0.191206+0.204897i)|\le1/40.
\]

It gives `A ≤ C`. It already includes the passage from periodic to bilateral profiles; the proof connects the certified actual spectral energy lower bound `4/3` to the upper bound `0.975279` times the same mean-square deviation. The local theorem does **not** establish that arbitrary entire functions produce such localized models. That is the bridge to finish.

## 4. Our correction and original mathematical audit

The posted Section 9.2 (printed page 15) misclassifies `u + 2v = 0 (mod E)` as an arithmetic progression in `{0,u,v}`. For `E=13`, `u=1`, `v=6`, the relation holds and none of the three residues is the midpoint of the other two.

The fix is the affine reflection `r ↦ v-r`. It maps `{0,-2v,v}` to `{0,v,3v}`, a sparse case. Because `ord(-2v) ≤ ord(v)`, the original order hypothesis ensures the sparse step has order at least ten. The existing all-pairs cyclic estimate applies, with the original radial ceilings unchanged. The swapped relation is symmetric. This needs no new mathematical estimate or table. The finite all-pairs audit checked 81 boxes and a strictly positive minimum comparison margin above `0.0017764236`.

Files:

- `references/original/paper.pdf` and `references/original/source/` are unchanged.
- `correction/CORRECTION.md` explains the error and its repair.
- `correction/section9_correction.patch` and `correction/main_corrected.tex` contain the separate proposed correction.
- `Correction.lean` proves the false-classification example and corrected algebra/order identities. `CyclicSparseMoments.lean` includes `corrected_same_sign_residue_bound` and handles zero amplitudes.
- `notes/independent_validation_20261124.md` and `audit/` preserve the broader mathematical review and executable Python/C++ checks.

The independent audit found no other decisive gap after this correction. It replayed, among other checks, all 216 Section 3 Bernstein inequalities; 1,147,740 plateau-matrix visited boxes; S (3,023 boxes); D (5,806 boxes); A (6,752 leaves); K (1,107 leaves); and the final spectral comparison. The checks use exact rational or outward-rounded integer interval arithmetic where required. These are different types of counts and must not be added together. In 26 S variable-ratio boxes, the conservative independent bounds proved positivity but did not reproduce the larger individual stored margin floors. The independent spectral cover uses 36 leaves instead of the paper's 46; the covered domain and required inequalities were verified. See the audit notes for the exact qualifications.

**Do not claim the independent audit is a formal proof.** The audit supports the corrected mathematical argument. Each remaining certificate needs a proved Lean interpretation, coverage and application to actual functions. A numerical pass, Python output or floating-point optimizer is not a Lean proof.

## 5. Remaining work: prioritized, concrete tasks

The next work should concentrate on three parallel branches, then join them. There is no known new mathematical conjecture to solve here, but substantial formalization remains. This is not a final one-line integration task.

### Branch A: finish bilateral curvature localization (Section 11, Tables A and K)

**Start here:** `notes/arithmetic_localization_through_a4.md`, `notes/arithmetic_a5_certificate.md`, `work_in_progress/README.md`.

Input is the actual A4 endpoint `ArithmeticLocalizationA4.exists_model`. It supplies one common conjugation, the original cap, `0.10 < ‖w_j‖ < 0.32`, and phase in `[0.6,1]`. It is not yet the disk needed by the periodic theorem.

1. Recover the A5 files from `work_in_progress/lean/Erdos513/` in a separate working branch. Its numerical cover was individually built and audited, but it is outside the frozen aggregate closure. It uses 208 positive row tables, 593 original rectangles and 648 checked rectangles after refinements. Rebuild the endpoint `Certificates.ArithmeticA5.exists_rows_lower_gt` and confirm the moment/coverage and standard-axiom records before importing it.
2. Complete the actual-profile A5 bridge, including the three depth groups, stronger virtual-circle cap, and depth-two correction. The existing note gives the exact semantic expression and identity `J = -1-(8/15)i`. Use proved radial, reflected and annular-sector modules instead of recreating them.
3. Resume A6 using the preserved semantic/checker/interval/leaf sources in `work_in_progress`. Complete its data, cover and actual analytic bridge; continue with the remaining Table A stages and K adjacent-pair localization. `scripts/certificates/prototype_arithmetic_a678.py`, the original `A-arithmetic-windows.json` and `K-adjacent-pairs.json`, and the exact audit results are available.
4. Deliver a single theorem that takes the capped bilateral model produced by the actual gap reduction, preserves the same cap (possibly with one conjugation/shift limit), and proves the required disk for all indices. Connect it to `PeriodicComparison.localized_bilateral_cap_ge`. No unproved localization hypothesis may remain.

### Branch B: complete S/D local gap exclusions (Sections 8–10)

**Start here:** `notes/surrogate_s_corner.md`, `notes/surrogate_parameter_certificates.md`, `notes/surrogate_norms.md`, `notes/correction_and_gaps.md`, and the original corrected TeX.

The hard infrastructure is already present: directed angular integration; rational phase enclosures; finite Parseval; surrogate norm convexity and Lipschitz estimates; box interpolation; transported row numerator cancellation; cyclic bounds including the Section 9 correction. The first full S corner is proved by `SurrogateSCorner.actual_margin_pos`: S/All-pairs/raw row 2 at `(7/10,14/25)` has margin greater than `1/20`. This is one corner, not a complete box or cover.

1. Extend the proved row verification strategy to all required S and D rows, parameter derivatives and corners. Use the raw tables preserved in `references/original/source/anc/` and the exact checker code in `audit/`.
2. Prove the parameter interpolation allowance and positivity over whole boxes, all non-row prunes, and complete closed-domain coverage. Preserve strict margins, rational threshold comparisons, and zero-width/boundary cases. Do not require exact reproduction of unnecessary stored margin floors if a smaller proved positive margin suffices.
3. Connect the verified table outputs to the actual three-knot dual estimates and prove the local exclusion lemmas, including the corrected sparse/all-pairs branch. Complete the peak, flat/drop, and reflected rise/flat exclusions required by `IncreasingGapReduction.eventually_constant_gap`.
4. Expose these as unconditional local-gap facts about the actual entire function under the source cap. A standalone Boolean table checker is not enough.

### Branch C: complete increasing-gap reduction (Sections 6–7)

**Start here:** `notes/mixed_gap_conditional.md`, `lean/Erdos513/IncreasingGapReduction.lean`, `notes/plateau_actual_knots.md`.

The conditional theorem `IncreasingGapReduction.bilateral_of_gap_comparisons` states the intended global reduction precisely. The 224-knot contradiction, coefficient transport, phase and residue classification, Bessel parameter constraints, and reciprocal-nonsummability lemma are already proved.

1. Recover the separate mixed-gap numerical implementation under `work_in_progress/lean/Erdos513/MixedSeparatedCertificate*.lean` and its dependencies. `separated_integral_comparison` is already written there; recompile, audit and integrate it. Do not count it as part of the 539-module aggregate until integrated.
2. Discharge `IncreasingGapReduction.ArithmeticTestComparison`. This is the genuine arithmetic-residue eight-term mean estimate, including the two-variable norm and large-order finite-polygon comparison. Use the exact source certificates and existing actual quadrature/cyclic tools.
3. Use the already proved `PlateauActualKnots.plateau_bound` and complete the reversal/truncation and uniform logarithmic length estimate needed for the nonsummable reciprocal series. Check the exact `Knots` indexing conventions. Consume the three local-gap exclusion conclusions from Branch B.
4. Prove the unconditional existence of a capped bilateral model starting with an arbitrary transcendental entire function whose eventual reciprocal ratio is strictly below the sharp theta norm. Keep the actual strict cap through the reduction; replacing it by the fixed localization threshold everywhere would lose the sharp contradiction.

### Final integration: prove the full sharp theorem

Use the standard contradiction route: if an admissible function has ratio limit inferior greater than `1/A`, positivity and the actual limit semantics supply an eventual bound `M/μ ≤ C < A`, with `C ≤ 85459/50000` and `C² < 3`. Construct its consecutive exposed indices and apply the finished Branch C reduction. Apply Branch A to put the resulting actual profiles in the localization disk with their original cap. `PeriodicComparison.localized_bilateral_cap_ge` gives `A ≤ C`, a contradiction. Establish the supremum bound for `Mt51a.B`, then combine it with `ThetaRoot`'s lower bound and existing attainment/uniqueness results.

Add a named theorem proving `Erdos513.Target.SharpMaximumTermTheorem` to the aggregate import closure. Prove any required Formal Conjectures statement adapter. Run an updated whole-project audit that explicitly includes the final theorem and records the new verified status. Only then describe the result as a complete Lean formalization.

## 6. How to build and resume without losing work

Unzip the full package and enter `erdos513_original_correction_lean/`. Start from the frozen `lean/` project, keeping all attribution and license files. The dependencies are pinned; `.lake` caches, toolchain binaries, and compiled products are intentionally not shipped.

```sh
cd lean
# Requires elan and the pinned Lean toolchain; use the included lock file.
lake exe cache get
lake build
lake env lean Erdos513/AxiomAudit.lean
cd ..
python scripts/verify_project.py
```

`lean/run_lake.py` is the packaged wrapper for the pinned environment. Consult the build notes for individual modules and memory constraints. `scripts/verify_project.py` verifies the component import closure and axiom lists; its existing version explicitly treats the full target as incomplete. Update it truthfully when the target is proved. Replaying the component build alone does not change that status.

To replay the independent mathematical certificate audit (separate from Lean):

```sh
cd audit
python -m pip install -r requirements.txt
python run_checks.py --list
python run_checks.py
```

A C++ compiler is needed by the relevant audit scripts. Use the per-module generation/build scripts in `scripts/certificates/` and `audit/certificates/` rather than regenerating all proofs at once. The source ZIP includes the original ancillary JSON tables and generated Lean sources; start from those. Toolchain and Mathlib downloads require network access and sufficient disk space. No exact clean-build runtime or memory requirement has been established in this handoff.

**Verification strategy that worked:** exact integer intervals and rational witness generation outside Lean; kernel-checked coverage and soundness inside Lean. Split large checks into small modules. Use balanced proof-transparent lookup tables, literal rational checkpoint values and separate equality proofs so later tests do not expand all Fourier sums repeatedly. `decide +kernel` is used for concrete checks; Python proposes witnesses but does not certify them by authority.

**Known failed route:** monolithic kernel evaluation of a large S-corner proof was killed with exit 137 after about 64 seconds. A spectral certificate also encountered memory limits during development. Chunked kernel checks, separately verified tables and incremental serial builds resolved these particular failures. See `notes/surrogate_s_corner.md`. Avoid reverting to one giant evaluator, or hiding the issue with `native_decide`, a custom axiom, `sorry`, or `admit`.

**Working discipline:** do not blindly copy all of `work_in_progress/` into the audited closure. Some files passed individual builds, some may be unfinished, and some contain prototype machinery. Recover only the dependencies for the current endpoint, rebuild them, inspect theorem hypotheses and axioms, import them explicitly, then update the aggregate audit and manifests. Preserve the frozen original as a rollback point. The next contributor should work on a new branch and report the proved theorem endpoints, not just module counts.

## 7. Attribution and prize submission

Preserve `ATTRIBUTION.md`, the separate original and corrected source copies, the paper's CC BY 4.0 attribution, and the Apache-2.0 license and modification notices for imported Lean code.

- **Original mathematical solution:** Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer. The original record discloses AI assistance. Do not claim that our group originated the sharp value or their proof.
- **Existing Lean foundations and interval kernel:** Tejasvi Singh Tomar, `maximum-term-bound`, tag v4, commit `2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1`, Apache 2.0. His separate weaker upper bound is `0.63005`. The local project reuses specified infrastructure, not his unproved hypotheses or an assumed sharp theorem.
- **New contribution in this package:** the Section 9.2 correction, independent audit, new proof choices, certificate machinery and partial AI-assisted Lean formalization. Identify actual human contributors and their roles when publishing. The correction is not represented as approved by the original authors, and solver-award credit is not established.
- **Future prize registration:** use [official participation rules](https://www.hejustinsun.com/prize/participation), reread them, and refresh the public submission/priority search. Earlier checks found no substantive matching submission for the actual problem, but that is not a guarantee of priority today. Prior unrelated or misnumbered PRs do not prove the actual result. A passing build, original paper and local correction do not automatically establish eligibility.

`submission/READINESS.md` retains the submission preparation. Before registration, identify the true formalizer and repository owner, publish the complete verified repository at an exact commit SHA, link the final theorem and statement mapping, provide dependency pins, build commands and final axiom audit, and disclose prior work and AI assistance. Do not submit another person's Lean proof as one's own. No submission has been made by this handoff.

## 8. Reading order and acceptance checklist

Read `README.md`, this handoff, `notes/formal_status.md`, `notes/statement_mapping.md`, `correction/CORRECTION.md`, and `notes/build_verification.json`. Then consult the branch-specific notes and the actual corrected TeX. In case of conflicting status statements, use the aggregate import manifest, inspect exact theorem declarations, and reproduce builds; do not infer completion from a historical note.

Completion means all of the following are true:

- [ ] Full S/D local exclusions applied to actual knots, with the correction.
- [ ] Mixed numerical estimates, plateau-length and gap reduction, no open hypotheses.
- [ ] Actual bilateral model exists at the original strict cap.
- [ ] All A/K localization stages prove the final disk.
- [ ] Universal upper bound for every admissible entire function, and actual `B ≤ 1/A`.
- [ ] Named theorem proves the full target; any required external statement adapter is proved.
- [ ] Reproducible clean build and final transitive axiom audit. No placeholders, custom assumptions, native proof oracle, or unjustified numerical inputs.
- [ ] Attribution, actual formalizer identity, commit, priority and submission requirements checked.

**Immediate recommended task:** integrate and re-audit the already individually developed A5 numerical cover and mixed separated integral comparison, in parallel with the remaining S/D table proofs. Those are the clearest places to reuse the preserved unfinished code. The final local spectral theorem and the critical-root theorem do not need to be rebuilt mathematically from scratch.

**Bottom line:** the project has genuinely verified major parts of both ends of the mathematical argument. The missing work is still substantial: global gap exclusions and final localization connect those ends. Do not advertise the complete sharp proof or promise an award until those steps and the exact target have been formally proved.
