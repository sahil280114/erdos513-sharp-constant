# A3: exact fixed-radius two-circle arithmetic exclusion

## Completed result

`Erdos513.Certificates.ArithmeticA3.exists_rows_lower_gt` is compiled and kernel checked. For every `x ∈ [0,8/25]` and `t ∈ [0,3/5]`, it produces a valid original positive row list whose exact fixed-radius lower expression exceeds `85459/50000`.

The normal final build completed successfully with 3128 jobs. The six endpoint axiom audit contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Actual mathematical expression

The semantic definition is `Erdos513.ArithmeticA3.rowLower`. Set `R=8/25`. The known term is

`Re(M(0,0) + R M(1,0) + chi(t) factor(M,x,1))`,

where

`factor(M,x,n) = R^(n−1) M(0,−n) + x^n R^(n−1) M(0,n) + M(1,−n) + x^n R^(2n) M(1,n)`.

Subtract the five norms at degrees 2 through 6, with weights `R^((n−1)(n−2)/2)`, and the exact rational tail `(1+R^21)R^15/(1−R^6)`. Every moment is computed from the actual original integer row entries and normalized by their positive total weight. The semantic expression includes the endpoint `x=0` without division by `x`.

## Checked finite data

- Original table: `A3` in `references/original/source/anc/A-arithmetic-windows.json`.
- Positive row tables: **135**, all preserved.
- Rejection rectangles: **394**, all preserved.
- Endpoint scale: **2^80**.
- Minimum exact directed margin: `4021994143973271033 / 604462909807314587353088`, greater than `6.6538 × 10^−6`.
- Full closed cover: `[0,8/25] × [0,3/5]`.

The actual row moments are carried by the previously proved `ArithmeticA2Certificate.MomentData` record, since the valid groups are still 0 and 1. A3 has its own fixed-radius interval verifier, soundness theorem, leaf record, and exact complete cover.

## Reproduction and trust boundary

From the project root, run `python scripts/certificates/generate_arithmetic_a3.py`, then `python scripts/certificates/build_arithmetic_a3.py`. From `lean/`, run `python run_lake.py build Erdos513.Certificates.ArithmeticA3` and `python run_lake.py env lean Erdos513/Certificates/ArithmeticA3Axioms.lean`.

The Python code only proposes integer certificate data. Every actual moment equality, square-root ceiling, interval rejection, and coverage decision is proved by Lean using `decide +kernel`. The generic interval and complex arithmetic soundness theorems prove their implications over the reals. The source rows and original inequalities are attributed to the original proof's supplementary table A; the Lean formalization and its exact certificate packaging are new verification work.

The analytic application to actual bilateral profiles is separately proved in the root-owned `ArithmeticA3Analytic.lean`. This finite certificate itself assumes no profile reduction and no external arithmetic oracle.
