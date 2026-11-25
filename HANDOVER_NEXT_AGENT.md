# Erdős 513 — complete continuation handover

**Update, 25 November 2026, evening push:** read `notes/continuation_20261125_push.md` first. The arithmetic comparison is now proved, the final theorem is assembled conditional on `PeakExclusion` and `DropExclusion` only, and the verified aggregate has 1,604 modules. The text below describes the state before that push.

Written 25 November 2026, 17:48 Europe/Amsterdam (16:48 UTC), at the user's explicit request to stop and hand over. **Work is stopped. The active build process trees were terminated. Resume only when requested.**

## Read this first

The universal sharp upper bound is **still unproved**. Do not claim completion, submission readiness, or that a passing component build proves the target. No submission, publication, or external message has been made.

The original user asked to continue the checkpoint, reuse existing mathematics, complete the full target without `sorry`, additional axioms, or unverified numerical assumptions, preserve attribution, and independently verify the final theorem. Their latest instruction was to stop and write this handover. They were told substantial work remains, likely multiple days rather than final cleanup; no reliable deadline or completion percentage was promised.

Repository: `/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean`

The app's latest workspace context points to a visualization directory. **That is not this Lean repository. Use the absolute repository path as your working directory.**

Read the original `HANDOFF.md`, this file, `notes/continuation_20261125.md`, the actual theorem signatures, and `correction/main_corrected.tex`. Earlier notes contain historical obligations now discharged; this document describes the latest working state.

User AGENTS instruction: **All Python scripts must have unbuffered verbose logging.** Run with `python3 -u`; new scripts configure stdout/stderr line buffering/write-through and DEBUG logging. No subagents were used; current developer policy prohibits delegation unless explicitly authorized by user or applicable instructions.

## Verified checkpoint and git

Branch: `continuation/upper-bound`.

Commits:
- `7bbc1c3`: supplied checkpoint imported into git.
- `2291799`: A5 and mixed/separated audit milestone.
- `f6e59b1`: A6–A8 milestone.
- `ae88bbe`: all eleven actual A localization stages complete.
- **`cf5c5ff`: complete K localization and its sharp bilateral comparison**, latest committed verified milestone.

The latest aggregate verification passed for **1,195 local modules and 52,691 imported project theorem declarations**. Allowed axioms only: `propext`, `Classical.choice`, `Quot.sound`. `notes/build_verification.json` includes exact source hashes and still has `full_sharp_target_proved: false`.

Reproduction logs:
- `notes/continuation_build_logs/aggregate_k_verification.log`
- `logs/lean_build.log`
- `logs/project_axioms.log`
- `notes/continuation_axioms.txt` (separate endpoint signatures and axiom inspection)

The aggregate imported source snapshot at `cf5c5ff` is verified. **Later S/D and mixed numerical work is mostly untracked and outside the aggregate closure. Do not mistake it for audited complete work.** A current working-tree status snapshot is saved as `notes/handover_git_status.txt`.

All original 539 mathematical/supporting Lean sources remain unchanged except the aggregate file's added imports. Original paper, source tables, corrected paper, archive, and attribution remain preserved. The original source manifests are checked by the verifier. Original mathematical authors: **Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer**. Reused Lean foundations and interval machinery: **Tejasvi Singh Tomar**, with existing Apache-2.0 notices. New work is AI-assisted formalization, not a claim to the original solution.

## Environment and commands

Lean 4.34.0, commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`.
Mathlib `5ed2965256430c3649e86755f9576b54eca72435`.
Nine pinned dependency checkouts and tracked-source cleanliness were independently checked.
Native macOS arm64 toolchain: `/Users/sahilchaudhary/.elan/toolchains/leanprover--lean4---v4.34.0`.

From repository root:

```sh
python3 -u lean/run_lake.py build Erdos513.ModuleName
python3 -u scripts/verify_project.py
python3 -u lean/run_lake.py env lean Erdos513/ContinuationAxioms.lean
python3 -u scripts/build_project_bounded.py --root Erdos513.SomeRoot --workers 2 --logs notes/continuation_build_logs/some_directory
```

Redirect verbose build output into a dedicated log. Never have two live builds writing the same log or compiling the same changed module. The bounded driver delegates all actual builds and final freshness validation to Lake. It was modified after the last commit to notice source/artifact timestamps and rebuilt dependencies; that change is **uncommitted**. Review it before use.

Hardware: 32 GB RAM. Disk last observed about **8.6 GiB free**, whole volume nearly full. Local `.lake/build/lib/lean` about 3.1 GB, local `.lake/build/ir` about 6.2 GB, Mathlib build about 3.1 GB. Monitor resource use before launching large batches. Do not remove user files to make space. Lake's local `Module.checkArtifactsExist` requires generated C files as well as oleans; blindly deleting C files causes rebuilds. Standard proof validation must remain enabled. Do not use `native_decide` or kernel bypasses.

## What is complete

### Original endpoints retained

Exact theta parameter existence/uniqueness and critical equations, strict norm interval, attaining transcendental entire function, original ratio limit inferior, exact lower bound, and local spectral comparison were already proved. They remain intact. The final target is `Target.SharpMaximumTermTheorem`, which is still only a proposition definition.

### Entire-function reduction already added and verified

- `StrictCapKnots.exists_knots_of_liminf_gt`: from the original ratio liminf being too large, obtains cofinal actual knots under one positive strict cap `C < A`, with `C^2 < 3`.
- `MixedSeparatedCertificate.separated_integral_comparison`: unconditional separated-residue comparison.
- `MixedPlateauLength`: finite Taylor reversal, logarithmic plateau-length bound, reciprocal-gap nonsummability.
- `MixedGapReductionVerified`: actual eventual-constant-gap and bilateral reduction, currently still conditional on arithmetic comparison and the three local gap exclusions.

### Branch A is COMPLETE: all A/K localization and bilateral sharp comparison

A1–A11 are fully connected to actual bounded bilateral profiles. A11 gives `0.228 < ‖w_j‖ < 0.308` and one common sector `0.633 < t_j < 0.696`, preserving the original cap and allowing one common conjugation.

K is now complete:
- `ArithmeticPairPolynomial`, `ArithmeticPairBridge`, `ArithmeticPairCoefficients`, `ArithmeticPairDisk`, `ArithmeticPairInterpolationCore`, `ArithmeticPairTensor`.
- Certificate semantics/checkers: `Certificates/RationalBoxCover`, `ArithmeticKDiskChecker`, `ArithmeticKCoefficients`, `ArithmeticKBounds`, `ArithmeticKChecker`, `ArithmeticKCertificate`.
- 395 source row tables, 1,107 original leaves, 2,213 tree nodes.
- 69 order prunes, 103 disk leaves, 935 comparison leaves.
- Generated `ArithmeticKRows000..098`, `ArithmeticKLeaves000..276`, `ArithmeticKData` all compiled; root freshness replay passed.
- Exact scale `2^80`, no additional refinement. Minimum checked surplus after the `10^-9` allowance: `2745991690216345269/1208925819614629174706176`.
- `ArithmeticPairBridge.rowLower_le_cap`: actual nine-circle interpretation with infinite tails and interpolation.
- `ArithmeticLocalizationK.exists_model`: final disk at all indices, same cap, optional common conjugation.
- **`ArithmeticLocalizationK.bilateral_cap_ge`**: every actual bounded bilateral model under the source threshold has cap at least the critical theta norm, **without a localization hypothesis**.

Scripts/data: `scripts/certificates/{prototype_arithmetic_k,generate_arithmetic_k}.py`, `data/arithmetic_k/`. Their generated mathematics and full endpoint are committed/audited.

## Branch C: arithmetic mixed comparison nearly assembled, numerical build unfinished

Analytic transfer is complete. `MixedArithmeticComparisonCore.comparison_of_ball_margin` proves `IncreasingGapReduction.ArithmeticTestComparison` from the actual torus margin `3/1000` on the half-ball `x >= 0`.

Analytic files (some committed through aggregate dependencies, the interpolation/sample files still untracked):
- `MixedArithmeticPolynomial`: exact eight-term test identity.
- `MixedArithmeticMean`: true torus average, continuity, convexity.
- `MixedArithmeticInterpolation`, `MixedArithmeticCubeCover`: cube interpolation, exact `1/100` loss, closed coverage.
- `MixedScalarQuadrature`, `MixedArithmeticQuadrature`: actual two-variable quadrature.
- `MixedArithmeticSamples`, `MixedArithmeticSampleBasis`: exact integer samples, reusable affine basis, optimized sum identity.
- `MixedArithmeticSymmetry`: conjugation across the third parameter.
- `MixedPolygonQuadrature`, `MixedArithmeticLipschitz`, `MixedArithmeticFiber`, `MixedArithmeticIntegral`: angular Lipschitz bound, polygon averaging, coprime permutation, gcd reduction, actual test integral.
- `MixedArithmeticComparisonCore`: final analytic implication.
- `MixedArithmeticComparison.lean`: final wrapper written but NOT compiled yet; imports `Certificates.MixedArithmeticData`.

The polygon error proved is `π/N`, larger than the paper's `π/(2N)` but sufficient at order at least 2048. The exact rational comparison absorbs it within the `3/1000` margin. No coprimality assumption is hidden; the actual gcd reduction is proved.

Numerics:
- 192 cubes of side `1/5`, 333 vertices, required vertex margin `13/1000`.
- 128 by 64 grid, existing kernel-verified 256th-root table.
- `generate_mixed_arithmetic.py` proposes all exact witnesses; minimum proposed margin is `1097655347503/82463372083200` (about .0133108).
- 16 `MixedArithmeticBasis00..15` modules, `MixedArithmeticRows`, 333 `MixedArithmeticVertex000..332`, root `MixedArithmeticData`.
- All basis modules and row identities passed.
- **Last completed vertices: 000 through 195.** The user-stop interrupted vertices 196 and 197; inspect artifacts before trusting them. No numerical failure occurred in completed vertices.
- Last progress: 375/513 local modules in this import closure. This count includes shared dependencies; it is not the number of vertices.
- The original bounded build process is STOPPED, not running in background.

Resume command:

```sh
python3 -u scripts/build_project_bounded.py --root Erdos513.Certificates.MixedArithmeticData --workers 2 --logs notes/continuation_build_logs/mixed_arithmetic_bounded > notes/continuation_build_logs/mixed_arithmetic_build.log 2>&1
```

Each vertex took roughly 22–28 seconds with two workers. The root module's `vertex_margin_checked`, `corners_checked`, `half_ball_margin`, and `ball_margin` have not yet been compiled. Fix any elaboration/memory problem there without weakening statements. Then build `MixedArithmeticComparison`, create a new unconditional wrapper around `MixedGapReductionVerified` supplying the arithmetic comparison, import/audit, and update docs. Preserve original source files where practical.

## Branch B: S/D still substantial; precise new progress

Full S/D tables, their application, radial estimates, and all local exclusions remain open. Source tables have 3,023 S boxes and 5,806 D boxes; D has 8,329 distinct used vertex rows plus fixed-row corners. These are not certified by the old Python audit alone.

### General actual-knot bridge: committed and audited

- `SurrogateFourierDuality.re_pairing_le`: true scalar circle mean bounded by the actual cyclic surrogate, then actual Fourier dual pairing.
- `ThreeKnotProfiles`: normalization by the positive maximum term; true Fourier coefficients, cap, phases, common-index transport.
- `ThreeKnotTransport.actual_transport`: exact three-pivot formula between three consecutive knots.
- `ThreeKnotDuality.actual_margin_nonpos`: combines actual transport and actual Fourier duality. Row-specific known-anchor and cyclic-cap inputs remain explicit; analytic duality is discharged.
- `ThreeKnotAnchors.norm_pivot_of_known`: all four actual exposed anchors have unit magnitude at their selected pivot.
- `SurrogateComputedSamples`: executable integer graph/AP/extra upper bounds, using already-proved integer checkers; rejected corrections safely fall back to the Euclidean upper bound. This is mathematical soundness, not unchecked numerical evaluation.

### Later S/D work: untracked, outside aggregate

1. `Certificates/SurrogateRoots512Data`, `SurrogateRoots512Block00..31`, `SurrogateRoots512`:
   - Shared 512th-root grid, **scale 2^40**, Taylor degree 48, error `1/2^37`.
   - All 32 blocks and the root module passed, including final Lake freshness validation at 16:41:45 UTC.
   - Initially tested at scale 2^30, then upgraded to reduce rounding loss. Current source is scale 2^40. Do not confuse the old log fragments or old precision.
   - Generator: `scripts/certificates/generate_surrogate_roots.py`.

2. `SurrogateIntegerQuadrature.lean`:
   - Previously compiled `point_value`, exact Gaussian-integer sample interpretation, complex norm scaling, and `mean_le_upper` using actual directed quadrature.
   - **CURRENT SOURCE FAILS BUILD due to TWO redundant tactics in newly added optimization lemmas.** Latest log: `notes/continuation_build_logs/surrogate_integer_quadrature.log`.
   - Errors: line 71 `No goals to be solved` (the trailing `ring` after `field_simp` in `upper_eq_fast`); line 79 `No goals to be solved` (trailing `exact_mod_cast h` after `gcongr` in `upper_le_fast`). Inspect lines; likely just remove the redundant tactics and rebuild. Do not assume until kernel checked.
   - New definitions: `sampleSum`, `fastUpper`; new lemmas `upper_eq_fast`, `upper_le_fast`. These extract a constant root-error sum rather than recomputing it at all 512 samples.

3. `SurrogateMonomialRows.lean`: COMPILED before the last quadrature edit.
   - Generic integer-exponent columns: pivot, radial powers, known flag, phase flag.
   - Exact rational transport interpretation and actual phase error.
   - Generic true coefficient vectors and transported numerator.

4. `SurrogateMonomialCorners.lean`: COMPILED before last quadrature edit.
   - Exact phase plus coefficient rounding bound for each column.
   - Euclidean coefficient norm bounded by coefficient l1 sum.
   - Exact rational numerator cast.
   - `value_le_rounded` transfers rounded-coefficient mean bounds to the actual monomial model.

5. `SurrogateDModels.lean`: COMPILED at scale 2^40 roots before last quadrature edit.
   - Three D models `(h,r)=(2,1),(5,4),(1,1)` with Euclidean, graph `eta=1/5`, and extra `(1/4,15/64)` norms.
   - 19 modes `-9..9`, two components, three knots.
   - Relative frequencies: component 0 `h*(n-1)`, component 1 `h*(n-1)+r-h`.
   - Known `(component,n)` anchors `(0,0),(0,1),(0,2),(1,3)`. Only `(0,2)` gets the free phase.
   - `sample_bound` proves computed bounds for each model.
   - Actual model coefficients/numerator/margin defined. Their application to actual knots after gauging and attenuation is still open.

6. `Certificates/SurrogateDCorner.lean`: COMPILED immediately before the first numerical D prototype, before last quadrature edit.
   - Data structure includes rounded coefficients at scale `2^40`, Taylor phase at scale `2^40`, shifted moments, mean upper witnesses.
   - Raw original row weights remain scaled by `2^30`.
   - `Data.margin_lower` proves the genuine D corner margin from these finite checks.
   - Current `upper_checks` still evaluates the expensive old `upper`, not `fastUpper`. The planned optimization has NOT been applied to this structure yet.

7. `Certificates/SurrogateDVertex_order6up_00009.lean`: generated first D prototype, **NOT VERIFIED**.
   - Original order >=6 row 9, point `(9/10,8/25,93/100)`.
   - Proposed exact lower floor `42215063103/500000000000`, original vertex floor `84430053/10^9`.
   - Compilation was deliberately terminated after about two minutes and ~12 GB RSS, before acceptance. No theorem from this module is counted as proved.
   - The bottleneck is repeated rational root-error summation in `upper_checks`, motivating `fastUpper` above.
   - Log: `notes/continuation_build_logs/surrogate_d_first_vertex.log`.
   - Generator `scripts/certificates/generate_d_corners.py` defaults to one used vertex in order>=6, supports `--model` and `--limit`. Pure Python exact arithmetic; NumPy and gmpy2 are NOT installed in this Python. One proposal generated in about .03 seconds. No need for NumPy for this generator.

8. `SurrogateTensorRemainder.lean`: COMPILED, independent of the broken quadrature edit.
   - `SeparatelyAffine`, `norm_remainder_le`: tensor interpolation errors add per coefficient.
   - `interpolant_margin_lower`: separately affine coefficient/numerator interpolants inherit the minimum true corner margin.
   - Needed to combine coordinate errors per coefficient BEFORE taking a Euclidean norm, matching the sharper Table D allowance. Full concrete row interpolation still open.

### Immediate next implementation steps

1. Fix the two redundant tactics in `SurrogateIntegerQuadrature`; rebuild.
2. Update `SurrogateDCorner.Data`: add integer `totals : Fin 3 → ℤ` and `sum_checks` bounding `sampleSum`; change `upper_checks` to `fastUpper ... totals ... <= uppers`. In `margin_lower`, chain `mean_le_upper`, `upper_le_fast sum_checks`, and the new rational upper check.
3. Update `generate_d_corners.py` to return/write integer sample totals and the corresponding proof fields. Its Python computation already has `total` for each knot, but does not return it currently.
4. Rebuild just the first D prototype; measure memory/time. If still expensive, split three knot sums into separate declarations/modules and/or use List-based exact sample summation and shared Fourier bases, as successfully done for `MixedArithmeticSampleBasis`. Prove every optimization equivalent to the semantic sum.
5. Once a complete first D vertex is efficient, generate/check all needed D vertices and fixed corners. Do not generate thousands of untested heavy modules prematurely.
6. Complete concrete derivative/interpolation bounds, closed cover and non-row prunes, and actual knot application. Then analogous S models and the more difficult fractional-power/coincident branch.

## Remaining mathematics in S/D — do not overlook

- Actual component phase gauges, attenuation to artificial radial ceilings, and transfer of numerical model margins to actual Fourier tests.
- Full residue classification, including relation-free and conditional two-edge norms. The corrected same-sign sparse case is already available; retain the correction.
- Strict-peak ordinary radial/two-point estimates and **weighted tail estimate** in corrected paper Section 9.1. The weighted Hilbert-space argument is not formalized yet.
- Coincident small-ratio bootstrap excluding `u <= 1/46`; ordinary and weighted non-row prunes; fractional real powers in coincident order>=4.
- D energy and known-test prunes.
- Complete closed-domain table coverage. Existing `RationalBoxCover` can be reused if a recursive partition can be recovered; original audit used volume/disjoint-interior coverage.
- Finite Taylor reversal for peak/drop orientation and rise/flat exclusion, using strict cap slack. Existing reversal is available but these applications are not done.
- Unconditional actual-knot statements `NoLatePeak`, `NoLateFlatDrop`, `NoLateRiseFlat`.

Read `correction/main_corrected.tex` roughly lines 350–590, and notes `surrogate_parameter_certificates.md`, `surrogate_s_corner.md`, `correction_and_gaps.md`. Existing exact audit code remains a source of untrusted witness generation and mathematical guidance:
- `audit/certificates/verify_d_rows.py`
- `audit/certificates/directed_quadrature.py`
- `audit/certificates/generate_s_surrogate_lean.py`
- `audit/analytic_reduction/check_s_peaks_exact.py`
- `audit/arithmetic_gaps/verify_sd_geometry_prunes.py`

The old first S corner (`SurrogateSCorner.actual_margin_pos`) is fully proved, but it is one corner only. All original sample/quadrature/interpolation soundness infrastructure should be reused.

## Final assembly after local exclusions

Supply the unconditional arithmetic comparison and S/D facts to the gap reduction. Obtain the actual bounded bilateral model at the same strict cap. Apply `ArithmeticLocalizationK.bilateral_cap_ge` to contradict `C < A`. Derive the universal bound for the original ratio liminf and the actual supremum `Mt51a.B`. Combine with `ThetaRoot` to prove a named theorem of type `Target.SharpMaximumTermTheorem`.

The external Formal Conjectures predicate adapter is still separate and unproved; see `notes/statement_mapping.md`. Do not silently substitute a different transcendence predicate or limit expression. Independently inspect the final statement and full transitive axiom dependencies, reproduce the build, and update verifier status only when the actual target is proved. Do not let an assumption equivalent to an open upper bound hide in a final wrapper.

## Practical Lean notes

- `decide +kernel` is used, never `native_decide`.
- For `Complex.ofReal` powers, `simp only` with explicit cast lemmas often avoids re-expansion loops; `Complex.div_ofReal_re/im` handles real denominators.
- `Rat.cast_ite` does not exist; use `apply_ite`.
- Fin literal vectors often need `norm_num` rather than `simp only`.
- `Continuous.prodMk` is camel case.
- `Equiv.sum_comp` should be qualified when Units permutation field resolution picks an unintended lemma.
- Use explicit function types in integral/continuity compositions to avoid huge metavariable elaboration.
- Simplifying both a definition and a semantic rewriting lemma at once can unfold the term before the lemma matches; perform semantic rewriting first.
- Bool `if` conditions may need `Bool.false_eq_true`/`ite_false` explicitly.
- The last two errors are redundant tactics, not failed mathematical inequalities.

## Stop-state integrity

The user-requested stop killed the active mixed build and descendants. No background monitoring or automation was scheduled. No remaining task build should be assumed alive. All files, generated witnesses, logs, and partial artifacts are retained. Untracked files are important work: do not clean them away. The verified milestone is `cf5c5ff`; later work must be rebuilt and audited before being represented as verified.
