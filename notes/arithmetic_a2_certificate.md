# A2: exact two-circle arithmetic exclusion

## Status and scope

The original A2 numerical cover is completely checked in Lean. The normal build of `Erdos513.Certificates.ArithmeticA2` completed successfully with 3158 jobs. This certificate proves an inequality for the **actual normalized moments of the original positive integer row lists**, with complete coverage of the source parameter rectangle. The independent analytic reduction from actual bilateral profiles is root-owned in `ArithmeticA2Analytic.lean`; the certificate does not assume that reduction or a precomputed list of moment values.

## Exact theorem

`Erdos513.Certificates.ArithmeticA2.exists_rows_lower_gt` states that, for every real `x ∈ [8/25,17/25]` and `t ∈ [0,1]`, there exists a valid original positive row list for which the exact two-circle lower expression exceeds `85459/50000`. The expression is defined in `Erdos513.ArithmeticA2`.

Its known part is the real part of `M(0,0) + x M(1,0) + chi(t) factor(M,x,1)`. Its five adverse disk contributions use the norms of the exact factors for degrees 2 through 6, weighted by `x^((n−1)(n−2)/2)`. The remaining tail is `(1+x^21)x^15/(1−x^6)`.

The factor is

`x^(n−1) M(0,−n) + x^(2n−1) M(0,n) + M(1,−n) + x^(3n) M(1,n)`.

Each moment is computed from the original integer row entries, using rational Cayley samples and the total positive row weight. No numerical moment is treated as an assumption.

## Certificate data and coverage

- Original source: `references/original/source/anc/A-arithmetic-windows.json`, table A2.
- Original row tables: **627**.
- Original rejection rectangles: **1564**.
- Endpoint scale: **2^80**.
- Minimum exact directed lower margin: `132816922834862359 / 1208925819614629174706176`, strictly above `1.0986 × 10^−7`.
- The full closed rectangle `[8/25,17/25] × [0,1]` is covered by a kernel-checked recursive rational split tree.

The data is divided into 20 moment modules and 25 leaf modules. Each `MomentData` record contains the actual rows, proposed moment enclosures, and a kernel proof that the exact moment evaluator returns those enclosures. Each `Leaf` contains its rectangle, five proposed square-root upper bounds, and a kernel proof of the complete interval rejection test. This keeps the numerical checks local and avoids repeatedly expanding large raw row expressions.

## Trust boundary

The Python generator only proposes exact integer values. General Lean theorems prove soundness of every interval operation, actual moment construction, phase enclosure, tail enclosure, square-root upper bound, and rectangle cover. All concrete acceptance claims use `decide +kernel`. No external numerical runtime, floating-point eigenvalue, or external replay result is a trusted premise. There are no proof placeholders or custom axioms.

## Reproduction

From the project root:

```bash
python scripts/certificates/generate_arithmetic_a2.py
python scripts/certificates/build_arithmetic_a2.py
```

From `lean/`:

```bash
python run_lake.py build Erdos513.Certificates.ArithmeticA2
python run_lake.py env lean Erdos513/Certificates/ArithmeticA2Axioms.lean
```

The moment modules are deliberately chained, and leaf builds use groups of four, to bound simultaneous memory use during kernel reduction. Build logs are in `notes/arithmetic_a2_build_logs/`. The axiom report is `notes/arithmetic_a2_axioms.txt`; the source hashes and numerical summary are in `notes/arithmetic_a2_manifest.json`.

## Attribution

The rational sample rows and original parameter rectangles come from the original proof's supplementary table A. The interval formalization, actual-moment verification, proof-carrying records, rational coverage tree, and Lean endpoint are new formal verification work. The finite inequality remains the original authors' mathematical certificate.
