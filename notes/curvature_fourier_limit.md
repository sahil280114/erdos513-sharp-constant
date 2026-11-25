# Actual coefficient limits and bilateral profile caps

These modules formalize the analytic limit passage in Section 11 of Howe,
Huffman, Kohlmeyer and Kruer, *The sharp constant in the Erdős maximum-term
problem*, [Hexagon 2611.00583v1](https://hexagonmath.org/2611.00583v1).
The new Lean work was prepared with AI assistance and uses the explicitly
attributed Tomar Cauchy and integration infrastructure.

## Exact production endpoint

`CurvatureBesselLimit.profiles_capped_of_approximations` takes a bilateral
curvature sequence and, for each center, actual arithmetic Fourier coefficient
approximations from entire functions capped by `C`. If `C²<3`, it proves

\[
|w_j|\le\sqrt{C^2-2}<1,\qquad |H_j(x)|\le C\quad(j\in\mathbb Z, x\in\mathbb R).
\]

The approximations are the explicit `EntireFourierApproximation` structure:
each sample records the function, proof of entire differentiability, positive
radius, nonzero complex normalizer, actual maximum-modulus cap, lower integer
frequency, positive arithmetic step, angular gauge and coefficientwise limit.
Thus no abstract uniform-approximation or infinite-profile-cap premise replaces
the analytic limit argument. The separate construction is now completed by
`LongArithmeticRuns.exists_bilateral_of_arithmetic_runs`; its endpoint has only
actual finite-knot hypotheses. See `curvature_runs_and_radii.md`.

## Proof components

- `FejerBasic.lean` proves the positive kernel is the normalized squared norm
  of a finite geometric sum and has exactly unit angular integral.
- `FejerConvergence.lean` proves the exact double-sum/Cesaro identity, including
  repeated frequencies, and convergence for genuinely convergent paired series.
- `FejerDual.lean` proves the cap for every positive-kernel test, preservation
  of every finite dual test under coefficientwise limits, and the infinite
  series value bound.
- `ArithmeticFourierProjection.lean` proves frequency shifts, positive integer
  dilations and angular gauges preserve the actual finite Fourier dual cap.
  Negative original Taylor frequencies are included through their zero extension.
- `CurvatureFourierLimit.lean` identifies the precise Laurent coefficient
  convention with the production curvature profiles and their half-angle
  phases. Both actual infinite tails are summed and their cap is inherited.
- `CurvatureBesselLimit.lean` transfers the genuine finite Taylor Bessel bound
  to the coefficient limits. The four coefficients at `−1,0,1,2` give
  `2+|w_(j−1)|²+|w_j|²≤C²`, which supplies the Gaussian radius before the
  profile-cap theorem is applied.
- `CurvatureCoefficientProducts.lean` proves the exact forward and backward
  triangular-product identities for finite coefficient windows, plus the
  angular gauge of two tied terms. These are the algebraic inputs to the
  subsequent exposed-run construction.

No division by a limiting curvature occurs. Zero curvature entries are allowed
throughout the infinite-series and cap passage. No uniform convergence of the
approximating entire functions on their varying circles is assumed.

## Boundary

This completes cap transfer once the stated coefficient approximations have
been constructed. It does not yet prove those approximations exist for an
arbitrary entire function with long equal-gap exposed runs, and does not prove
the separate localization certificates. The complete sharp target remains
unproved. The authoritative aggregate build/axiom record is
`build_verification.json`.
