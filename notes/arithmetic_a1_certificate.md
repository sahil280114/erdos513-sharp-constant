# Table A1: actual positive angular rows

The complete first arithmetic-window certificate is proved in Lean.
`Certificates.ArithmeticA1.exists_rows_lower_gt` states that for every
`x` in `[0.68,0.962]` and `t` in `[0,1]`, an actual finite list of positive
angular rows has the exact A1 lower expression strictly greater than
`171/100`. The theorem returns the row list together with its validity
and the inequality for its genuine complex moments.

All 69 original rectangles and all 49 original row tables are preserved.
The moment definitions retain the integer weights and both sample
parameters; a sample is `chi(v/2^18)`, with the null parameter denoting
`-1`. `ArithmeticRows.lean` defines the actual normalized moments and
proves that normalized nonnegative row averaging preserves a common
bound. `ArithmeticA1.lean` defines the source's exact real lower function,
including genuine complex norms and the exact square-root tail factor.

The generic complex endpoint evaluator proves enclosures of these actual
moments directly from the integer row data. All 49 generated moment arrays
are checked against that computation by `decide +kernel`. The 69 leaf
checks verify the six upper-root witnesses, the finite lower comparison,
and strict positivity. A separate rational split tree proves coverage of
the whole closed rectangle. The minimum generated lower margin is exactly
`351632996584491850885 / 1208925819614629174706176`, exceeding
`0.0002908639975`.

The endpoint and its supporting files compile in the pinned normal build
(3,106 jobs). The separate 13-declaration axiom audit is in
`arithmetic_a1_axioms.txt`; source hashes and generator details are in
`arithmetic_a1_manifest.json` and `data/arithmetic_a1/manifest.json`.

The first parameter exclusion follows when the separate analytic theorem
shows this same lower function is at most the cap for a bounded bilateral
model. That analytic implication is not an additional numerical oracle:
the certificate endpoint is stated for the original complex moments and
real formula so that it can be connected directly. The certificate alone
does not prove the universal sharp maximum-term theorem.

The angular rows, the parameter window, and the lower formula are from
Howe, Huffman, Kohlmeyer, and Kruer, Hexagon2611.00583v1, Section 11/Table A1.
The generic endpoint checker, exact moment bridge, cover proof, and Lean
verification are new AI-assisted formalization work.
