# A4: exact sector-sensitive two-circle exclusion

## Completed theorem

`Erdos513.Certificates.ArithmeticA4.exists_rows_lower_gt` proves that for every real `x ∈ [0,1/10]` and `t ∈ [3/5,1]`, an original positive row list has exact sector-sensitive lower value greater than `85459/50000`.

The final normal build passed with 3128 jobs. All eight audited endpoints have only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The numerical theorem has no convexity premise: the actual rational rays are proved to have unit norm and positive oriented cross product, and the general proved sector-support convexity theorem supplies the needed property.

## New support verification

The semantic expression is `Erdos513.ArithmeticA4.rowLower`. It uses the fixed radius `R=8/25`, the same actual row moments and sharp tail as A3, and the exact annular-sector support function with inner radius zero for degrees 2 and 3. Higher degrees use disk norms. The degree-n sector rays are `chi(3/5)^(n(n−1))` and `chi(1)^(n(n−1))`.

`Certificates.RationalComplex.supportCheck_sound` proves exact correctness of the rational branch decisions in the piecewise support formula, including its square-root branch. `Certificates.ComplexCornerBound` proves that a convex real function on a complex rectangle is bounded by its values at the four corners. The checker combines those results with ordinary, proved interval complex powers for the phase factors. No sampled phase or unverified trigonometric bound is used.

## Finite data

- Original table: A4 in `references/original/source/anc/A-arithmetic-windows.json`.
- Original positive row tables: **49**, all preserved.
- Original source rectangles: **171**.
- Verified rectangles: **183**. Exactly 12 source rectangles are bisected once in phase so the simpler interval-power phase enclosure retains a positive margin.
- Endpoint scale: **2^80**.
- Minimum exact directed lower margin: `208211635659151463227 / 1208925819614629174706176`, greater than `0.00017222`.
- The kernel-checked recursive split tree covers the complete closed rectangle `[0,1/10] × [3/5,1]`.

The original arithmetic rows are unchanged. The slight refinement is a formal-verification implementation choice; the final complete cover is independently checked in Lean.

## Reproduction

Run `python scripts/certificates/generate_arithmetic_a4.py`, then `python scripts/certificates/build_arithmetic_a4.py` from the project root. From `lean/`, run `python run_lake.py build Erdos513.Certificates.ArithmeticA4` and `python run_lake.py env lean Erdos513/Certificates/ArithmeticA4Axioms.lean`.

Python proposes integer and rational data only. The proof checks all actual row moments, every support corner, all remaining disk norm bounds, each final lower margin, and the full cover using ordinary kernel reduction. The original authors supply the rows and comparison strategy; the exact interval checker, convex rectangle proof, rational support certificates, and Lean coverage proof are new formal verification work.

The analytic bridge from actual bilateral curvature profiles, and the common-sign synchronization needed for its sector premise, are separate root-owned modules.
