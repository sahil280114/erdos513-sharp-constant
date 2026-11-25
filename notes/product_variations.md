# Actual cyclic profile variations

## Status

All eight modules below compile with the pinned Lean 4.34.0 toolchain. They
formalize the product-remainder estimates used in Section 12 of the
Howe–Huffman–Kohlmeyer–Kruer manuscript, Hexagon2611.00583v1. The mathematical
estimates remain attributed to those authors. The finite telescoping proof and
Lean implementation were prepared with AI assistance for this project.

This is a completed analytic component. It is not a proof of the final sharp
comparison or of Erdős 513. In particular, no spectral lower bound is a premise
or conclusion of these modules.

## Actual endpoint theorem

`Erdos513.CurvatureVariations.actual_average_remainder_budgets` applies to every
positive period `L`, every constant complex curvature `w`, and every
perturbation vector `v : ZMod L → ℂ` satisfying

\[
\|w\|\le153/500,\qquad \|w+v_k\|\le153/500,\qquad
\|v_k\|\le e,\qquad e\ge0.
\]

The profile is the actual infinite bilateral profile from
`CurvatureProfiles.lean`, evaluated on the periodic lift of the finite vector.
Write `U` for its actual first product variation, `E₂` for its actual second
product variation, `E = H − H_* − U`, and

\[
\Delta^2=\frac1L\sum_k\|v_k\|^2.
\]

The theorem proves

\[
\|E\|_2\le e\frac{211}{100}\Delta,\qquad
\|E'\|_2\le e\frac{111}{10}\Delta,\qquad
\frac1L\sum_k|E_k-E_{2,k}|\le e\frac{161}{50}\Delta^2.
\]

The derivative in the second inequality is Lean's actual `deriv`. Termwise
differentiation and uniform summable derivative bounds have been proved.
There is no hypothesis assuming any of these remainder estimates.

`actual_pointwise_variation_budgets` proves the three pointwise bounds for
`G = H − H_*` and its actual first and second angular derivatives:

\[
|G|\le e\frac{13}{5},\qquad |G'|\le e\frac{91}{10},\qquad
|G''|\le34e.
\]

`actual_first_average_budgets` proves the two corresponding RMS bounds
`‖G‖₂ ≤ (13/5)Δ` and `‖G′‖₂ ≤ (91/10)Δ`.

## Proof mechanism

1. `ProductExpansion.lean` defines exact ordered-product remainders of every
   order. For a leading factor `a+b`, the remainder of order `r+1` obeys
   `R_{r+1}(head::tail) = a R_{r+1}(tail) + b R_r(tail)`. The zero-order
   remainder is the full product. This proves the endpoint-radius binomial
   estimate without assuming an integral Taylor remainder theorem.
2. `ProductAverages.lean` proves finite Cauchy–Schwarz and Minkowski bounds,
   and applies the recursion to obtain normalized RMS and mean-absolute
   remainder bounds. Each perturbation factor is an actual permutation of
   the same finite vector, so its second moment is invariant. Repetitions of
   the same shift are allowed.
3. `CyclicProducts.lean` flattens every powered curvature product into its
   repeated factors and proves that the number of factors is `T_n`.
   `ProductCoefficients.lean` identifies its first-order term explicitly as
   `w^(T_n−1) Σ_{r<n}(n−r)v_{k+r}` (with the corresponding reverse shifts).
4. `FiniteAverageSeries.lean` passes the finite norm bounds to convergent
   infinite sums. `VariationSeries.lean` uses the six rigorously proved
   infinite scalar budgets from `SpectralTail.lean`.
5. `VariationDerivatives.lean` proves differentiation under the series.
   `CurvatureVariations.lean` identifies the series with the actual cyclic
   profile minus its explicitly defined first and second product variations.

## Files and reproducibility

The main import is `Erdos513.CurvatureVariations`.

- `lean/Erdos513/ProductExpansion.lean`
- `lean/Erdos513/ProductAverages.lean`
- `lean/Erdos513/FiniteAverageSeries.lean`
- `lean/Erdos513/CyclicProducts.lean`
- `lean/Erdos513/ProductCoefficients.lean`
- `lean/Erdos513/VariationSeries.lean`
- `lean/Erdos513/VariationDerivatives.lean`
- `lean/Erdos513/CurvatureVariations.lean`

The component audit is `lean/Erdos513/ProductVariationAxioms.lean`, and its
output is `notes/product_variation_axioms.txt`. It lists all 108 named theorem
declarations in these files. All use only `propext`, `Classical.choice`, and
`Quot.sound`. Some algebraic declarations use fewer. No `sorry`, `admit`,
additional axiom, native decision shortcut, or kernel-check bypass occurs in
the source files. `notes/product_variation_source_manifest.json` records their
exact source hashes.

From the Lean project directory, run:

```sh
python run_lake.py build Erdos513.CurvatureVariations
python run_lake.py env lean Erdos513/ProductVariationAxioms.lean
```

## Remaining boundary

These files discharge the analytic product-remainder and derivative estimates.
The quadratic variation is defined as the genuine degree-two coefficient of
the finite products. Its full cyclic Fourier multiplier identity, the lower
bound after combining the active-angle quadratic forms, and the global
reduction/localization needed for the sharp extremal theorem remain separate
proof obligations. No successful build of this component establishes them.
