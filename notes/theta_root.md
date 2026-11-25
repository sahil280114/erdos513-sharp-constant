# Actual validated theta critical root

## Status

`Erdos513.ThetaRoot` has compiled with the pinned Lean 4.34.0 toolchain. Its root existence, strict active-norm enclosure, uniqueness in the complete source parameter box, and actual transcendental entire-function consequences are unconditional. The global comparison `B ≤ activeNorm⁻¹` is a separate proof obligation; this file does not assert that comparison or the complete `SharpMaximumTermTheorem`.

The mathematics of the theta residual and its use in the maximum-term problem is credited to Howe, Huffman, Kohlmeyer, and Kruer, *Hexagon2611.00583v1*. The new validated-root implementation and derivative bridge were prepared with AI assistance. This is not a claim of original authorship of the underlying result.

## What is proved

The actual residual is


F(q,t,y) = (R_y(q,t,y), R(q,t,1)−R(q,t,y), R_q(q,t,1)R_t(q,t,y)−R_t(q,t,1)R_q(q,t,y)).


Here `R` is the original infinite theta squared-value function. The six joint complex jets are genuine convergent infinite series. Their Frechet derivatives are proved on an open domain, then composed with `(q,t,y) ↦ (q arc(t), y)`. All ten real jet formulas, the three residual components, and all nine Jacobian entries are derived by actual chain and product rules. `ThetaNewtonAnalytic.actualResidual_eq_zero_iff` identifies the resulting zero equations with the original `Target.criticalEquations`, including the actual one-variable `deriv` expressions.

The exact rational center is

- q = 280254492427389197 / 10^18;
- t = 434601754699965735 / 10^18;
- y = 638040014212835629 / 10^18.

The validated box has sup-norm radius `10⁻¹⁰`. Kernel-checked interval certificates prove every coordinate of `J F(center)` has absolute value at most `10⁻¹⁷` and every entry of `I−J DF(x)` has absolute value at most `10⁻⁴/3` throughout this box. The finite jets retain indices 0 through 11, and actual infinite remainders are proved below `10⁻²⁴`. Each row sum of the derivative error matrix is therefore at most `10⁻⁴`. The residual margin plus contraction radius is at most the original radius.

The generic theorem uses the real sup norm on `Fin 3 → ℝ`, proves that the actual Newton map maps the closed ball to itself and is a contraction, then applies Banach's fixed-point theorem. The small derivative error also proves injectivity of the preconditioner in finite dimension, so no matrix-inverse hypothesis is hidden in the root existence statement.

## Stable interfaces

- `ThetaRoot.existsUnique_actualResidual_root`: unique actual zero in the rational Newton box.
- `ThetaRoot.criticalPoint`: a canonical choice of that zero.
- `ThetaRoot.criticalPoint_parameterBox` and `criticalPoint_criticalEquations`: all original critical-triple hypotheses, discharged.
- `ThetaRoot.criticalPoint_activeNorm_bounds`: strict `1.70917142 < activeNorm < 1.70917143`.
- `ThetaRoot.criticalPoint_unique`: uniqueness throughout the full source box, using the separately proved angular shape and periodic rigidity.
- `ThetaRoot.existsUnique_critical_triple_parameterBox`: unique critical triple in the full source box.
- `ThetaRoot.exists_critical_triple_with_bounds`: compact existential root plus norm enclosure.
- `ThetaRoot.criticalPoint_entire_isTranscendental`, `criticalPoint_inv_activeNorm_le_B`, and `criticalPoint_liminf_ratio`: actual entire-function consequences.
- `ThetaRoot.exists_critical_triple_with_entire`: bundles all target conclusions except the global equality for `B`; it contains the proved direction `activeNorm⁻¹ ≤ B`.

## Audit and source integrity

`ThetaRootAxioms.lean` prints the axioms of all 21 named theorems in `ThetaRootGeometry.lean` and `ThetaRoot.lean`. Every theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. The audit log is `notes/theta_root_axioms.txt`; the SHA-256 manifest is `notes/theta_root_source_manifest.json`.

The generic validated-root and matrix interfaces have separate audits. The actual differential, joint analytic, and numerical certificate modules also have separate audits. No `sorry`, `admit`, additional axiom, `native_decide`, or kernel bypass is used in this chain.
