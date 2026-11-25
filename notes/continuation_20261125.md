# Continuation of the supplied checkpoint — 25 November 2026

The universal sharp upper bound remains unproved. No theorem of
`Erdos513.Target.SharpMaximumTermTheorem` has been added, and no submission has
been made. The original mathematical attribution and the original/corrected
paper copies are unchanged.

## New proof endpoints

`ArithmeticLocalizationA11.exists_model` is the strongest completed localization
endpoint. It keeps the original cap and a single common choice of conjugation,
and proves `57/250 < ‖w j‖ < 77/250` with phase parameters in
`(633/1000,87/125)`. The A9, A10 and A11 covers check 1,120, 796 and 516
rectangles, respectively, with 11, 12 and 12 original positive row tables.
Every moment, mass, support, square-root witness and cover is kernel checked.
The common `ArithmeticWindowBridge.rowLower_le_cap` connects these data to
actual infinite profiles and the general corrected virtual-circle bounds.
A9 and A10 cover their whole radial floor strips directly. A11 uses the
existing attained-maximum theorem, applies A10 to that genuine limit model,
and excludes its maximum in all four exact radius slabs. It then bounds the
original model by that maximum.

The final K disk remains open. Its new verified supporting modules prove the
actual nine-circle caps and corrections (`ArithmeticPairCaps`,
`ArithmeticPairRows`), the two actual product-sector estimates
(`ArithmeticPairProducts`), the exact uniform tail for every group
(`ArithmeticPairTail`), and the angular second-derivative allowance
(`ArithmeticChiDerivatives`). These facts are not a completed K numerical cover.

`ArithmeticLocalizationA8.exists_model` is the preceding localization
endpoint. It keeps the original cap and a single common choice of conjugation,
and proves `19/100 < ‖w j‖ < 31/100` with phase parameters in
`(31/50,18/25)`. A6 and A7 successively prove the strict lower radii `17/100`
and `19/100`. The complete covers check 50, 105, and 1,771 rectangles for
A6, A7, and A8 respectively. All three use `ArithmeticA6Analytic.rowLower_le_cap`,
which connects four actual row groups, exact depth-two correction, annular
supports through product degree six, and the full infinite tail.

A7 covers the entire radial strip by refined rectangles. This gives a direct
kernel-checked alternative to the source's slope estimate; no boundary-only
test is substituted for the full strip. The generator is
`scripts/certificates/generate_arithmetic_a678.py` and its external arithmetic
only proposes witnesses for `decide +kernel`.

Two general results are also proved for the later stages:
`CurvatureCorrectedVirtual.norm_virtualSymmetric_le_corrected` gives the exact
sector correction at every depth satisfying `R^(n+1) ≤ m^n`, and
`CurvatureVirtualTail.norm_virtual_sub_truncation_le` gives the source allowance
`2 R^(T_(N-K)) / (1-R^(N+1-K))` for every virtual depth at most K.

`ArithmeticLocalizationA5.exists_model` completes the actual-profile A5 stage.
Starting with a capped bilateral model bounded by a positive radius below one,
it produces the same model or its one common conjugate, keeps the **original
cap C**, and proves for every curvature:

- `3/20 < ‖w j‖ ≤ 8/25`;
- `w j = ‖w j‖ * chi(t)^2` for a parameter `3/5 ≤ t < 19/25`.

The proof uses the recovered complete A5 numerical cover and newly proved
analytic connections:

- `ArithmeticSectorCorrection`: the linear functional on the actual sector
  majorizes the modulus, using the existing conic decomposition.
- `ArithmeticA5Virtual`: the actual reflected depth-two profile satisfies the
  corrected cap with the exact `3/400` slack.
- `ArithmeticA5Rows`: exact three-group angular moments and the corrected
  weighted average.
- `ArithmeticA5Series`: the six-term expansion and the full infinite-tail bound
  `(1+R^35) R^10 / (1-R^5)`, including zero central modulus.
- `ArithmeticA5Analytic.rowLower_le_cap`: every valid original row has its
  actual semantic lower value at most the cap.

`MixedSeparatedCertificate.separated_integral_comparison` is recovered from
the preserved development sources and rebuilt. It proves the separated-residue
integral comparison unconditionally, with all 256 bins checked in the kernel.

`MixedPlateauLength` completes the finite Taylor reversal and plateau-length
argument. For a strict increase of actual consecutive gaps, it proves

`gap (k+1) * (log(radius (k+2)) - log(radius (k+1))) < log 2500`.

It retains all selected maximum terms exactly in a sufficiently long Taylor
polynomial, uses the strict cap to control the truncation error, reverses that
finite polynomial, and applies `PlateauActualKnots.plateau_bound`. Consequently,
an eventually increasing cofinal knot sequence has a nonsummable reciprocal-gap
series. The preserved `MixedTaylorTruncation` source needed one elaboration fix:
explicit types for the point and closed-ball membership in its uniform-series
bound. The original development copy is retained unchanged.

`MixedGapReductionVerified.bilateral_of_gap_comparisons` incorporates both
results. The separated comparison and logarithmic-length bound are no longer
hypotheses. Its remaining substantive premises are exactly:

1. `IncreasingGapReduction.ArithmeticTestComparison`;
2. `NoLatePeak`;
3. `NoLateFlatDrop`;
4. `NoLateRiseFlat`.

The theorem still requires the actual entire function, cofinal knots, strict
cap and `C^2 < 3`. It preserves that same cap in the resulting bilateral model.
It is a **conditional reduction**, not the universal upper bound.

`StrictCapKnots.exists_knots_of_liminf_gt` proves the start of the final
contradiction directly from the original ratio limit inferior. If
`0 < A < sqrt 3` and `A⁻¹ < Analytic.lowerRatio f`, it constructs cofinal actual
knots and a positive cap `C < A` with `C^2 < 3`. It does not replace the original
bounded-ratio limit inferior by a real limsup of an unbounded reciprocal.

`SurrogateNormsIntegerSamples` is also recovered and checked: its integer
graph/AP/extra sample tests imply bounds on the actual surrogate norms. These
soundness results do not constitute any new complete S/D box or table.

## Verification and preservation

The supplied 539 source hashes were checked before editing. Of those sources,
only `lean/Erdos513.lean` changes, by adding imports. All original mathematical
and supporting Lean proofs remain byte-for-byte unchanged. All eleven source
files match the original manifest in both preserved source copies.

The latest fresh aggregate verification completed on 25 November 2026.
The transitive axiom scan passed for
**47,794 theorem declarations across 790 local modules**;
only `propext`, `Classical.choice`, and `Quot.sound` occur. The source scan found
no `sorry`, `admit`, axiom declarations, `native_decide`, or enabled kernel-check
bypass. Every pinned dependency's actual git revision and tracked-source
cleanliness were also checked.

The authoritative source hashes and verification results are in
`build_verification.json`; its `full_sharp_target_proved` field remains **false**.
The supplied checkpoint is retained in git commit `7bbc1c3`.

Fresh working build logs are under `notes/continuation_build_logs/`; archived
per-stage build logs were preserved separately and restored to their supplied
contents. `ContinuationAxioms.lean` prints the new endpoint signatures and
their transitive axioms independently of the full project scan.

The new bounded build driver limits simultaneous local compilations. Its final
root build still delegates all freshness and dependency checks to Lake. Python
drivers use unbuffered verbose logging. The aggregate verifier also checks the
actual git checkout and tracked-source cleanliness of every locked dependency.

## Remaining route to the full target

Continue with the adjacent-pair K disk. The A11 model now supplies its exact
lower radius, upper radius, and phase window. All eleven A stages are complete.
The full S/D exclusions and the arithmetic-residue eight-term mean estimate
remain open. Once those are proved, use `StrictCapKnots`, the improved gap
reduction, final localization, and `PeriodicComparison.localized_bilateral_cap_ge`
to obtain the universal contradiction. Only then combine the result with
`ThetaRoot` to prove the complete target.

Original mathematical solution: Will Howe, Grant Huffman, Jensen Kohlmeyer and
Liam Kruer, Hexagon 2611.00583v1. Reused Lean foundations and interval machinery:
Tejasvi Singh Tomar, with the existing Apache-2.0 notices. This continuation is
additional AI-assisted formalization work, not a new claim to the original
mathematical solution.
