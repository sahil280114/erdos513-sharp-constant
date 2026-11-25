# Actual periodic mean comparison

## Result

`Erdos513.PeriodicMeanComparison.actual_weighted_quadratic_le_budget` combines
the proved actual averaged nonlinear lower tests, the three actual Taylor
upper caps, and the actual cancellation of the weighted first variation.

Let `w=q·Theta.arc t`, `a=arccos(√y)`, and let `λ` be the actual source weight
`Certificates.SpectralWeight.activeWeight w y`. With `h=24/25`, write

\[
Q_x=\left\langle 2\Re(\overline{H_*(x)}E_{2,k}(x))
+h|U_k(x)|^2+Kp\ell_k(x)^2+cq\ell_k'(x)^2\right\rangle.
\]

At zero the parameters are

\[
(K,c,p,q)=(14/5,31/1000,5/8,1/4),
\]

and at both signed interior angles they are

\[
(K,c,p,q)=(1/5,17/500,7/10,3/4).
\]

The theorem proves, for the actual infinite cyclic profiles and their actual
first and second product variations,

\[
\lambda Q_0+\frac{1-\lambda}{2}(Q_a+Q_{-a})
\le \bigl(\lambda B_0+(1-\lambda)B_1\bigr)\Delta^2,
\]

where `B₀` and `B₁` are precisely the corresponding
`ScalarComparison.errorBudget` values. No first-order term remains, and
no cancellation hypothesis is assumed: the cancellation is proved using the
theta critical equations and the actual complex parameter gradient.

`actual_weighted_quadratic_le_margin` further proves

\[
\lambda Q_0+\frac{1-\lambda}{2}(Q_a+Q_{-a})
\le\frac{975279}{1000000}\Delta^2.
\]

`actual_weighted_quadratic_le_rms_sq` gives the convenient weaker upper bound
`≤Δ²`. The numerical bound is conservative: it uses the larger of the two
source error budgets. The actual weight lies in `(7/25,3/10)`, proved by the
infinite-series weight certificate, so no independent weight hypothesis is
needed.

## Exact assumptions and interface

Import:

```lean
import Erdos513.PeriodicMeanComparison
```

The three endpoints assume only:

1. A positive period, represented by `[NeZero L]`.
2. `Target.parameterBox q t y` and `Target.criticalEquations q t y`.
3. `∀k, ‖w+v k‖≤153/500` and `∀k, ‖v k‖≤101/4000`.
4. `∀x, ‖baseProfile w x‖≤171/100`.
5. `∀x k, profileValue w v x k≤Theta.activeNorm q t²`.

The definitions `quadraticMean` and `weightedQuadraticMean` expose the exact
spatial expression for the Fourier identity. The theorem `mean_eq_realMean`
identifies its normalized average with `CyclicFourier.realMean`, used by the
Fourier modules. The expression includes both signed interior tests; no
symmetry assumption on the perturbed profiles is present.

The full-profile cap is the comparison premise. The base-amplitude hypothesis
is explicit in this component; the wrapper described below discharges it.

## Wrapper with analytic side conditions discharged

`Erdos513.PeriodicTestBounds` imports the proved uniform base cap and removes
items 3's radius condition and item 4 above. The base cap follows throughout
the full parameter box from the certified explicit reference profile and the
proved `13/5` variation bound. The perturbed radius follows directly from

\[
|w+v_k|\le0.2804+0.02525=0.30565<0.306.
\]

The final wrapper
`PeriodicTestBounds.actual_weighted_quadratic_le_rms_sq` therefore assumes
only the parameter box, the actual critical equations, the epsilon bound on
the deviations, and the actual full-profile squared cap. Its variant
`actual_weighted_quadratic_le_rms_sq_of_norm_cap` takes instead
`∀x k, ‖fullProfile w v x k‖≤Theta.activeNorm q t` and proves the needed
squared-value cap internally. Exact-budget and `0.975279`-margin wrappers are
also available in the same namespace.

The wrapper's five theorems are audited separately in
`notes/periodic_test_bounds_axioms.txt`, with source hashes in
`notes/periodic_test_bounds_source_manifest.json`.

## Attribution, audit, and proof boundary

The mathematical comparison and numerical constants are due to
Howe–Huffman–Kohlmeyer–Kruer, Hexagon2611.00583v1, Section 12. This Lean
formalization was prepared with AI assistance.

The audit source is `lean/Erdos513/PeriodicMeanComparisonAxioms.lean`; its
output is `notes/periodic_mean_comparison_axioms.txt`. Exact source hashes and
the theorem count are in `notes/periodic_mean_comparison_source_manifest.json`.
Only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` occur.

The Fourier identity equating the displayed spatial quadratic expression to
the certified spectral form is a separate obligation. Once that identity is
connected to the spectral `4/3` lower bound, this comparison forces
`Δ²=0`. The minimizer existence and uniqueness and the global entire-function
reduction remain additional parts of the full sharp theorem. This component
does not claim that the complete proof or prize submission is ready.
