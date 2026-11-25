# Sound interval certificate infrastructure

## Proven modules and provenance

The four modules `IntervalArith`, `IntervalEncl`, `IntervalBasic`, and
`IntervalEnclSound` port Tejasvi Singh Tomar's proved arithmetic/enclosure
infrastructure from `maximum-term-bound`, tag `v4`, commit
`2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1`, under Apache-2.0.
The exact original and local paths, SHA-256 values, and modifications are
recorded in `interval_source_manifest.json`.

The modifications preserve the arithmetic and mathematical proofs. They add
explicit attribution, use the dedicated namespace
`Erdos513.Certificates.IntervalKernel`, and replace broad upstream imports with
narrow local imports. The upstream midpoint definition `Dy.mid` is extracted
unchanged from `Mt51aCert/KTree.lean`; no old K/J datasets or assumed global
certificate hypotheses are imported.

The new modules `IntervalOps`, `IntervalExpr`, `IntervalDAG`,
`IntervalAnnotatedDAG`, and `IntervalBox` extend this foundation with
additional arithmetic operations, checked reciprocal/square-root witnesses,
and a compositional expression checker.

## Stable checker boundary

`RE.Encl E a x` means the actual real number `x` lies within radius
`a.r / 2^E` of center `a.c / 2^E`. `CE.Encl` gives the corresponding
componentwise complex enclosure. The port proves soundness of dyadic
arithmetic and comparisons, upward rounding, integer upper square roots,
rounded real and complex multiplication, and Taylor enclosures of real and
complex exponentials under their stated hypotheses.

The new `RE.encl_iff_scaled` identifies a real enclosure with its exact integer
endpoint inequalities. Soundness is proved for addition, negation,
subtraction, integer constants, and powers.

`RE.invCheck E a b` checks integer inequalities proving that a proposed output
enclosure `b` contains `1/x` whenever `a` contains `x`. The checks enforce
strict positivity of the input's lower endpoint and verify both reciprocal
endpoint inequalities. `RE.invCheck_sound` proves that implication for actual
real division.

`RE.sqrtCheck E a b` similarly checks a proposed enclosure for `Real.sqrt x`.
It enforces nonnegative input and output lower endpoints and verifies the
squared endpoint comparisons. `RE.sqrtCheck_sound` proves soundness for the
actual real square root. These functions do not trust a witness-generating
program: any proposed witness must pass the integer checks.

`RExpr` represents expressions built from inputs, integer constants, addition,
negation, multiplication, powers, inverse, and square root. Its mathematical
`eval` function ignores enclosure witnesses. Its computable `check` function
propagates proved enclosures and rejects failed reciprocal or square-root
witnesses.

The main general theorem is:

`Erdos513.Certificates.IntervalKernel.RExpr.check_sound`

Given enclosures for the real inputs, successful evaluation of the checker
proves that the returned interval contains the actual expression's value.
`RExpr.positive_of_check` derives strict positivity of that value when the
returned integer lower endpoint is positive.

`IntervalDAG` provides the same guarantees for shared straight-line programs.
`Instr` has inputs, integer constants, arithmetic, powers, and checked inverse
or square-root instructions. References address values in the append-only
array already computed. Out-of-range references have explicit value zero in
both the interval and the real semantics, so an erroneous index cannot make
the soundness theorem false. The intended formula translation must still be
checked independently.

`Program.check_sound` proves simultaneous real enclosure of the full returned
array. `Program.checkPositive_sound` proves strict positivity of every listed
output whenever `Program.checkPositive` returns true and the real inputs lie
in the input enclosures. The program's real semantics ignore the witness
vector; reciprocal and square-root nodes identify proposed witnesses only by
an index, allowing the same program to be checked on many different boxes.

For large certificate instances, `IntervalAnnotatedDAG` supports proposed
enclosures for every graph node. Each local check verifies the instruction's
result against its proposed enclosure and verifies that every reference has a
strictly smaller index. `Annotated.check_sound` then proves all enclosures by
strong induction. Its real-valued function `Annotated.value` is defined from
the graph and actual real inputs alone; it does not use any proposed interval
or reciprocal/square-root witness. `Annotated.positive_of_check` derives
strict positivity of an output from the proved enclosure and positive lower
endpoint.

The annotated representation uses balanced, proof-transparent lookup trees.
This makes lookup logarithmic during kernel reduction. Initial direct-array
implementations exhausted memory on late graph indices; those failed build
attempts did not produce a certificate theorem. The successful representation
checks exactly the same arithmetic and reference conditions. Its finite proof
chunks use `decide +kernel`, with asynchronous theorem elaboration disabled to
keep memory bounded.

`IntervalBox` proves `RE.ratRangeCheck_sound`: exact rational endpoint
inequalities certify that a real interval lies inside a dyadic enclosure.
This connects the rational geometry of a cover with the interval program's
input assumptions.

## Scope

This is an actual mathematical soundness result for reusable certificate
checkers, including real-function semantics. The Section 12 finite graph
application is documented separately in `spectral_formalization.md`. The full
analytic spectral theorem additionally requires identification of the graph
formulas with the manuscript's analytic quantities and a proved bridge from
the independent bounded error coordinates to the actual infinite-series
tails.

Both expression trees and shared expression graphs now have proved soundness
theorems. The original Python Section 12 replay is a useful source of formulas
and test boxes, but is not itself a Lean proof.

## Reproduction and trust audit

```bash
python lean/run_lake.py build Erdos513.Certificates.IntervalAnnotatedDAG
python lean/run_lake.py env lean \
  /absolute/path/to/lean/Erdos513/Certificates/IntervalAxiomAudit.lean
```

Build and axiom outputs are recorded under `logs/interval*_build.log` and
`logs/interval_axioms.log`. The formalization introduces no new axioms or
unfinished proof terms. Exact certificate acceptance should be proved with
kernel reduction; native evaluation is not a proof assumption in this
infrastructure.
