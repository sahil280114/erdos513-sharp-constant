# Section 12 finite spectral certificate formalization

**Update:** the complete formula identification and substitution of actual
infinite-series tails are now proved in `SpectralInfinite.lean`. See
`spectral_formula_bridge.md` for that theorem and its precise remaining
scope. This note documents the underlying finite certificate.

## Completed result

The module `Erdos513.Certificates.SpectralMatrices` builds successfully with
the project's pinned Lean 4.34.0 and Mathlib revision. Its imported finite
certificate contains 42 boxes covering the full real parameter domain,
2,050 graph instructions per box, 13 checked reciprocal/square-root witnesses
per box, and six positive output tests per box.

In total, Lean checks 86,100 graph-node transitions, 546 reciprocal/square-root
witness uses, and 252 positive output tests. The transitions are split into
714 proof chunks of at most 128 nodes. Every finite acceptance fact is proved
with kernel reduction, using `decide +kernel`. The implementation does not
use native evaluation as a proof assumption.

Let `V(i)` denote the actual real value of node `i` in the explicit graph.
The main theorem applies throughout

\[
q\in[0.28010,0.28040],\quad
t\in[0.43450,0.43472],\quad
X\in[-1,1],\quad
y\in[0.633,0.643],
\]

and for all 28 independent error coordinates in
\([-10^{-12},10^{-12}]\). It proves

\[
V(2026),V(2027),V(2031),V(2044),V(2045),V(2049)>0.
\]

The graph evaluator uses actual real addition, multiplication, powers,
division, and square root. Its definition ignores all proposed interval values
and all inverse/square-root witnesses.

The formalization also proves the exact determinant identities

\[
V(2031)=V(2026)V(2027)-V(2021)^2,
\qquad
V(2049)=V(2044)V(2045)-V(2042)^2.
\]

Consequently, both symmetric matrices

\[
\begin{pmatrix}V(2026)&V(2021)\\V(2021)&V(2027)\end{pmatrix},
\qquad
\begin{pmatrix}V(2044)&V(2042)\\V(2042)&V(2045)\end{pmatrix}
\]

have strictly positive quadratic forms on every nonzero real vector. This
conclusion is proved in Lean, not inferred from floating-point eigenvalues.

## Exact theorem interfaces

All application theorems are in namespace `Erdos513.Certificates.Spectral`.

- `cover`: every point of the full `X,y` rectangle lies in one of the 42
  rational leaf rectangles.
- `leaf_input_enclosures`: the real parameter assumptions and leaf membership
  imply every dyadic input enclosure required by the checker.
- `all_nodes_checked`: all 2,050 local graph checks succeed for each leaf.
- `positive_on_domain`: every listed output has strictly positive actual real
  value under `Domain env`.
- `six_finite_tests_positive`: the six strict inequalities as one conjunction.
- `environment_domain`: packages ordinary parameters `q,t,X,y` and 28 bounded
  noise coordinates into the graph's total input function.
- `positive_for_parameters`: states positivity directly with these ordinary
  parameters and noise bounds.
- `determinant_first_identity`, `determinant_second_identity`: the exact
  determinant equations displayed above.
- `first_finite_matrix_positive`, `second_finite_matrix_positive`: strict
  positivity of the two quadratic forms on nonzero vectors.

The extra zero coordinates in the total input function occur only after the
32 explicitly named graph inputs. `environment` sets them to zero
automatically; they impose no restriction on the 28 error coordinates.

## Soundness and exact arithmetic

`IntervalAnnotatedDAG` proves the general checker theorem
`Annotated.check_sound`. A certificate supplies an enclosure for every node.
The checker verifies that each instruction produces the supplied enclosure
and that every referenced node has smaller index. Strong induction then
proves that each enclosure contains its actual real graph value. Reciprocal
and square-root outputs must pass the proved integer endpoint conditions from
`IntervalOps`.

All enclosures use integer centers and radii with denominator `2^60`. The
q/t bounds, rational leaf endpoints, and error bounds are connected to these
enclosures through the proved `RE.ratRangeCheck_sound` theorem. The generated
cover proof uses exact rational arithmetic and real linear arithmetic. It
checks the full rectangle including its boundary.

The certificate generator is untrusted. Wrong intermediate values, invalid
references, failed witnesses, a nonpositive output, or an incomplete cover
would prevent the corresponding Lean theorem from compiling.

Balanced lookup tables are used to make certificate lookup logarithmic during
kernel reduction. Initial versions using long arrays exhausted memory during
late-node checks. Those attempts produced no acceptance theorem. The final
representation retains the same arithmetic and dependency checks while
fitting the available memory. Generated files disable asynchronous theorem
elaboration, and the supplied build driver limits module-level concurrency.

The earlier independent Python replay used endpoint intervals and found a
36-box cover. The formal checker uses the proved center-radius arithmetic and
therefore uses its own 42-box cover. Both cover the same parameter rectangle;
the Lean proof checks its 42-box geometry directly.

## Provenance and remaining scope

The intended finite spectral formulas come from Section 12 of Will Howe,
Grant Huffman, Jensen Kohlmeyer, and Liam Kruer's *The sharp constant in the
Erdős maximum-term problem*, Hexagon 2611.00583v1. The manuscript and source
are preserved under `references/original/`. The new graph generator follows
the independently written exact audit in `audit/verify_section12.py`.

The arithmetic foundation ports four modules from Tejasvi Singh Tomar's
`maximum-term-bound`, tag `v4`, under Apache-2.0. Exact original/local hashes
and modifications are recorded in `interval_source_manifest.json`.
`spectral_source_manifest.json` records the generated spectral inputs,
generators, and Lean source hashes.

The finite graph-level result is now accompanied by a complete identification
with the independently specified spectral forms and actual infinite sums.
`SpectralInfinite.actual_spectral_matrix_positive` proves the strict matrix
bound for all intermediate weights, with the true analytic tails substituted.

The remaining formal obligations include the cyclic Fourier energy identity,
the perturbation/remainder argument and its active-angle hypotheses, and the
global reductions/localization needed for the original Erdős 513 theorem.
The matrix certificate and its semantic bridge do **not** by themselves prove
the manuscript's full analytic spectral theorem or the sharp constant.

## Reproduction

From the package root:

```bash
python scripts/certificates/generate_spectral_dag.py
python scripts/certificates/emit_spectral_lean.py
python scripts/certificates/build_spectral_leaves.py --workers 2
python lean/run_lake.py build Erdos513.Certificates.SpectralMatrices
python lean/run_lake.py env lean \
  /absolute/path/to/lean/Erdos513/Certificates/SpectralAxiomAudit.lean
```

The final build output is in `logs/spectral_build.log`. Per-leaf outputs and
the bounded-concurrency build report are in `logs/spectral_leaf*_build.log`
and `logs/spectral_leaf_builds.json`. The axiom audit is in
`logs/spectral_axioms.log`. The audit checks both representative finite
acceptance facts and the final semantic/matrix theorems.

The completed axiom audit reports only the standard logical foundations
`propext`, `Classical.choice`, and `Quot.sound` for the semantic theorems.
The representative finite block checks depend only on `propext`. No extra
axiom, unfinished proof term, or native-computation trust axiom appears.
