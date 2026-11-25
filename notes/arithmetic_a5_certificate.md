# A5: corrected depth-two arithmetic exclusion

## Continuation: actual profiles connected

`ArithmeticA5Analytic.rowLower_le_cap` now proves the full actual-profile
interpretation, including the corrected depth-two row and infinite tail.
`ArithmeticLocalizationA5.exists_model` yields `3/20 < ‖w_j‖ ≤ 8/25` and
`3/5 ≤ t_j < 19/25` while preserving the original cap. See
`continuation_20261125.md` for verification and remaining A6–K obligations.

## Completed result

The full A5 numerical stage is compiled and kernel checked. `Erdos513.Certificates.ArithmeticA5.exists_rows_lower_gt_radial` excludes `[1/10,3/20] × [3/5,1]`; `exists_rows_lower_gt_phase` excludes `[3/20,8/25] × [19/25,1]`. The unified theorem `exists_rows_lower_gt` takes the union of these two strips. Each theorem produces an actual original positive row list whose exact corrected three-circle lower value exceeds `85459/50000`.

The final normal build passed with 3152 jobs. All twelve audited endpoints use only `propext`, `Classical.choice`, and `Quot.sound`.

## Semantic expression and correction

`Erdos513.ArithmeticA5` defines the exact expression before extracting the source's common radial powers. There are three groups: ordinary depth 0, ordinary depth 1, and corrected depth 2. The known term has moment weights `1`, `R`, and `R^3`, with `R=8/25`, plus the constant `C0(1−3/400) mass(rows,2)`.

The normalized degree-n factor contains the two moment powers for each depth g:

`R^(T(n−1)+T(g)−gn) M(g,−n) + x^n R^(T(n−1)+T(g)+gn) M(g,n)`.

At degree 2 the factor receives the correction `−C0 mass(rows,2) J`, after multiplication by `chi(t)^2`. The checker proves the exact identity `J=−1−(8/15)i` from the original sector rays. Degrees 2 and 3 use sector supports with inner radius zero; higher degrees use disk norms. The tail is exactly `(1+R^35)R^10/(1−R^5)`.

The numerical evaluator retains the source radial factorization for degrees 2 through 6. `ArithmeticA5Intervals.factor_eq_reduced` proves its equality to the full semantic factor. The known degree-one term is evaluated directly.

## Finite data and coverage

- Original positive row tables: **208**, all preserved.
- Original source rectangles: **593**.
- Verified rectangles: **648**. Exactly 55 source rectangles are bisected once to accommodate the elementary interval-power phase enclosure.
- Endpoint scale: **2^80**.
- Minimum exact directed lower margin: `1772786884362215 / 37778931862957161709568`, greater than `4.6925 × 10^−8`.
- Two separately kernel-checked recursive covers prove the complete closed union of the source strips.

The new reusable `ArithmeticGroupedMoments.MomentData` contains raw original rows, proposed moment intervals for frequencies −9 through 9, and exact rational group masses. Kernel proofs verify all moment intervals and all masses against the actual normalized row definitions. Its general real soundness theorems supply the exact moment and mass identities used by the lower checker.

## Reproduction and attribution

From the project root, run `python scripts/certificates/generate_arithmetic_a5.py`, then `python scripts/certificates/build_arithmetic_a5.py`. From `lean/`, run `python run_lake.py build Erdos513.Certificates.ArithmeticA5` and `python run_lake.py env lean Erdos513/Certificates/ArithmeticA5Axioms.lean`.

The original rows and mathematical comparison come from supplementary Table A5. The exact interval implementation, common-factor equality, correction identity, actual group-mass verification, refinements, and Lean cover proof are new verification work. Python only proposes data; all concrete acceptance facts use ordinary `decide +kernel`. The actual-profile and strong-virtual-circle analytic reduction is separately root-owned.
