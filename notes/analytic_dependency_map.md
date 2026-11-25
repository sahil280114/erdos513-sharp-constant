# Analytic dependency map for the Erdős 513 formalization

**Status at the latest audited checkpoint:** the eight imported analytic modules, new analytic bridges, the complete Section 2 family limit, and its connection to the Section 3 infinite-series numerical certificate compile under the project's pinned Lean 4.34.0 / Mathlib `5ed2965256430c3649e86755f9576b54eca72435`. The sharp Erdős 513 theorem is **not yet proved** by these modules. The actual critical triple, uniqueness in the full source box, its strict norm enclosure and attaining entire function are now proved in `ThetaRoot.lean`. The unrestricted sharp upper bound remains a separate mathematical obligation.

## Source and attribution

The source is Tejasvi Singh Tomar's [maximum-term-bound repository, tag v4](https://github.com/tejasvi/maximum-term-bound/tree/v4), checked out at commit [`2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1`](https://github.com/tejasvi/maximum-term-bound/tree/2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1).

The repository is present as a shallow sparse checkout in `vendor/maximum-term-bound`. Its `LICENSE` is Apache-2.0, and its `CITATION.cff` requests citation of Tomar's paper:

- *An explicit bound below 2/pi for the maximum term of an entire function*, [DOI 10.5281/zenodo.23716682](https://doi.org/10.5281/zenodo.23716682).
- Accompanying certificates, code and Lean proof, [DOI 10.5281/zenodo.23716683](https://doi.org/10.5281/zenodo.23716683).

Upstream pins Lean `v4.35.0-rc3` and Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`. The eight modules selected here compile on the existing 4.34.0 project without changing their mathematical declarations or proofs. The local derived copies add attribution/modification notices and replace import prefixes `Mt51a.` with `Erdos513.Tomar.`. Their namespace remains `Mt51a`. Original and local file hashes are recorded in `tomar_source_manifest.json`.

Preserve the upstream license and citation files when distributing these modules. Any later substantive changes to derived files should also be recorded in their modification notices.

## Exact upstream scope

The upstream final theorem is the universal upper bound

\[
\liminf_{r\to\infty}\frac{\mu(r,f)}{M(r,f)}\le\frac{12601}{20000}=0.63005,
\qquad B\le0.63005.
\]

It is **not** the new sharp value near `0.58507882` and does not establish the new extremizing construction. The upstream final theorem requires its generated certificate modules, which were not downloaded or rebuilt for this analytic reuse task. Its README reports a complete kernel proof; this local work independently rebuilt only the hand-written analytic closure listed below.

Definitions such as `HypK`, `HypJ`, `FrequentlyClaim` and `LiminfClaim` are proposition definitions. Merely importing `Hypotheses.lean` proves none of them. The local import closure does not import upstream `Mt51aK.Main` or treat its specialized numerical hypotheses as assumptions for the new target.

## Actual analytic definitions retained

`Erdos513/Tomar/Statement.lean` defines:

| Declaration | Mathematical meaning |
|---|---|
| `Mt51a.coeff f k` | `iteratedDeriv k f 0 / k!` |
| `Mt51a.maxModulus f r` | Supremum of `‖f z‖` on the complex circle of radius `r` |
| `Mt51a.maxTerm f r` | Supremum of `‖coeff f k‖ * r^k` over natural `k` |
| `Mt51a.IsTranscendentalEntire f` | Complex differentiability everywhere and disagreement with every complex polynomial function |
| `Mt51a.B` | Supremum of the actual limit inferior of `maxTerm/maxModulus` over those functions |

`AnalyticBasic.lean` proves that the relevant quotients lie in `(0,1]` for positive radii and that the function class is nonempty, using `Complex.exp`. Thus the real limit inferior and supremum here have their intended bounded meanings.

Do not introduce an unrestricted real-valued `limsup (M/μ)` as an equivalent definition of the paper's extended-real `Q`: `M/μ` can be unbounded, whereas a conditionally complete real limsup has default behavior outside its boundedness hypotheses. The target can be stated directly using `B` and the bounded ratio, as done here, or use an extended-real limsup with the proper bridges.

## Closed reusable upstream theorems

All declarations below were compiled locally, not merely located in source.

| Local module | Principal declarations | Use in the new proof |
|---|---|---|
| `Tomar/Statement` | Definitions above | Exact original analytic statement |
| `Tomar/Hypotheses` | `l1`, `cis`, finite trigonometric definitions | Normalized angular integration notation; the named numerical hypotheses remain unproved here |
| `Tomar/Cauchy` | `coeff_eq_cauchyPowerSeries`, `coeff_mul_pow_eq_integral` | Actual Taylor coefficients equal circle Fourier coefficients |
| `Tomar/Dual` | `cc`, `cc_eq_integral`, `norm_sum_cc_mul_le` | Integer-indexed coefficient extension and arbitrary finite Fourier dual windows |
| `Tomar/Events` | `hasSum_coeff`, `tendsto_term`, `exists_coeff_ne_zero_ge`, `exists_isMax`, `maxTerm_eq_of_isMax` | Taylor expansion, tail decay, unbounded support and attainment of maximum terms |
| `Tomar/Events` | `isMax_mono`, `exists_isMax_gt`, `bddAbove_isMax`, `exists_event` | Active indices increase with radius; unbounded active indices and arbitrarily late two-knot events |
| `Tomar/Corollaries` | `term_le_maxModulus`, `maxTerm_le_maxModulus`, `maxTerm_nonneg`, `maxModulus_pos` | Cauchy coefficient inequality and well-defined positive quotients |
| `Tomar/Invariance` | `l1_comp_sub`, `l1_comp_mul`, `l1_mul_unimodular`, `l1_window` | Angular translation, integer dilation, phase and frequency-shift invariance |
| `Tomar/Equal` | `cc_natCast`, `cc_of_neg`, `norm_cc_natCast`, `norm_cc_le`, `cc_scale`, `l1_const_mul`, `window_normalized` | Normalized coefficients and exact radial transport |
| `Tomar/Equal` | `equal_case` | An actual analytic five-mode equal-gap event parametrization, independent of its later numerical certificate |

### Important event-scope limitation

`Mt51a.exists_event` provides radii `r₀ ≤ r₁` and indices `n₀<n₁<n₂` attaining maximum terms in the pattern `(n₀,n₁)` at `r₀` and `(n₁,n₂)` at `r₁`. It does **not** itself assert a consecutive cofinal sequence. The separate new `ExposedSequence.lean` now supplies the stronger construction: under an eventual cap below `√3`, it excludes triple ties and constructs strictly increasing consecutive exposed indices and knot radii tending to infinity, with unique active indices between them. It also proves positive gaps and nonsummability of logarithmic plateau lengths. This stronger conclusion is proved by the new module, not silently imported from Tomar's narrower event theorem.

## New proved bridges

### `Erdos513/AnalyticBasic.lean`

The namespace is `Erdos513.Analytic`.

- `ratio`, `lowerRatio`: abbreviate the genuine quotient and limit inferior.
- `maxTerm_pos`, `ratio_pos`, `ratio_nonneg`, `ratio_le_one`: positivity and Cauchy bounds.
- `ratio_eventually_mem_Ioc`, `ratio_bounded_below`, `ratio_bounded_above`: filter bounds needed by real limit inferior lemmas.
- `lowerRatio_nonneg`, `lowerRatio_le_one`: boundedness of each function's extremal quantity.
- `lowerRatio_le_of_frequently`: an arbitrary constant bound at arbitrarily late radii implies the corresponding limit inferior bound.
- `B_le_of_lowerRatio_le`, `lowerRatio_le_B`, `B_le_one`: constant-independent bridges to the supremum.
- `iteratedDeriv_polynomial`, `exp_isTranscendentalEntire`, `transcendentalEntire_nonempty`, `B_nonneg`: the actual admissible class is nonempty and `0≤B≤1`.
- `B_eq_of_upper_and_attainer`: a proved universal upper bound and a proved attaining function identify the exact supremum. The two substantive hypotheses are explicit arguments, not hidden axioms.

### `Erdos513/AnalyticTransport.lean`

- `normalizedCoefficient` is the actual integer-indexed Taylor coefficient divided by a complex normalizer.
- `cc_ne_zero_of_isMax`, `norm_cc_eq_maxTerm_of_isMax`, `normalizedCoefficient_self`, `norm_normalizedCoefficient_le_one` connect normalization to genuine active terms.
- `normalized_window_bound` proves the arbitrary finite Fourier dual inequality under an actual circle-norm cap.
- `three_knot_window_bound` sums this inequality at three radii, retaining genuine entire functions and Taylor coefficients.
- `normalizedCoefficient_transport` is the exact radial monomial transport identity.

The three-knot theorem currently uses the scalar trigonometric `l1` norm. The manuscript's sharper cyclic surrogate norms and their interpolation estimates require additional proofs; they are not being conflated with this existing bound.

### `Erdos513/ThetaAnalytic.lean`

This module uses the actual coefficients and entire-function series in `Theta.lean`. For every real `t` and `0<q<1`, it proves:

- `formalSeries_radius`: the scalar formal power series has infinite convergence radius, from its exact norm ratio `q^(n+1)` tending to zero.
- `hasSum_entire`, `summable_entire`: the defining series converges to its declared value at every complex argument.
- `hasFPowerSeriesOnBall_entire`, `analyticAt_entire`, `differentiable_entire`: the function is complex analytic and differentiable everywhere.
- `coeff_entire`: its actual derivative-defined Taylor coefficients are precisely the defining coefficients.
- `isTranscendentalEntire_entire`: all these coefficients are nonzero, excluding every polynomial.
- `knotRadius`, `knotRadius_pos`, `tendsto_knotRadius_atTop`: the explicit positive radii `q^(-(k+1))` escape to infinity.
- `isMax_knot`, `isMax_knot_succ`: the indices `k` and `k+1` both attain the genuine maximum term at the `k`-th knot.
- `term_knot_value`, `maxTerm_knot`: that maximum term is exactly `q^(-triangular k)`.

The knot proof establishes monotonic growth of coefficient-term magnitudes up to index `k` and monotonic decay from index `k` onward. It does not assume a maximum-term formula from the manuscript.

### `ThetaBilateral`, `ThetaPairing`, `ThetaLimit` and `ThetaExplicitBound`

The Section 2 family analysis is now proved through the actual target's limit inferior:

1. `ThetaBilateral.lean` defines the negative Laurent tail as `arc t / z * entire q t ((arc t)^2 / z)`, the natural-index representation of indices `-n-1`, and proves its summability. The bilateral sum is complex differentiable away from zero.
2. `entire_functionalEquation`, `bilateral_functionalEquation` and `bilateral_scale_pow` prove the exact one-sided recurrence and iterated bilateral scaling, including the complex phase factors. `norm_negativeTail_le` bounds the discarded tail by `1/(‖z‖-1)` when `‖z‖>1`.
3. `maxModulus_knot_error` passes that uniform error to the actual circle suprema. `tendsto_maxModulus_div_maxTerm_knots` and `tendsto_ratio_knots` prove convergence of the genuine knot ratios to the bilateral unit-circle norm and its reciprocal.
4. `ThetaPairing.lean` proves the Laurent pairing identity with the actual infinite `innerSeries`, the exact equality `‖bilateral(circlePoint)‖² = squaredValue q t (cos x²)`, and surjectivity of the angle parametrization onto the circle. Thus a bound on the original infinite `R` supplies a bound on the bilateral circle norm. The conditional `bilateralNorm_eq_activeNorm_of_le` exposes precisely the missing hypothesis: every angular value of `R` must be at most its value at `y=1`.
5. Root-authored `AnnulusComparison.lean` applies the complex maximum modulus principle to `f(z)/z^n` on a closed annulus. If the same coefficient is active at both endpoints, a common bound for `M/μ` extends throughout the annulus. `ThetaLimit.lean` covers all sufficiently large radii by successive knots, and proves `lowerRatio_entire`: the actual limit inferior of `μ/M` equals `bilateralNorm⁻¹` for **every** `0<q<1` and real `t`.
6. `ThetaExplicitBound.lean` combines the pairing with the kernel-proved Section 3 polynomial certificate and infinite Gaussian tail. At its explicit rational parameters, `explicit_bilateralNorm_le` gives the bound `U+10⁻²⁰`, and `explicit_bilateralNorm_lt` gives the strict upper bound `1.70917143`. `explicit_bilateralNorm_inv_gt` bounds its reciprocal below by `100000000/170917143`. Together with `Theta.inv_bilateralNorm_le_B`, this is a genuine numerical lower bound for the original extremal quantity `B`.

These are not proofs of the Section 4 global theta minimizer or of the sharp universal upper bound for arbitrary entire functions. The explicit rational function is a certified near extremizer, while exact optimality is still the remaining target.

### Parameter continuity, compact minimization and derivatives

- `ThetaContinuity.lean` proves a Gaussian majorant against arbitrary exponential weights, a bound for the actual odd-cosine polynomials on any bounded real `y` interval, joint continuity of `innerSeries` and `squaredValue` at every `0<q<1`, and uniform convergence on fixed parameter boxes. The real phase parameter is unrestricted.
- `ThetaMinimization.lean` proves that every `y∈[0,1]` is a squared cosine, the exact formula `bilateralNorm = sSup (sqrt(R) '' [0,1])`, continuity of the bilateral norm in its admissible parameters, and existence of a minimum on every nonempty closed rectangle strictly inside `0<q<1`. This is compact-domain minimum existence, without the manuscript's still-unproved global localization or uniqueness.
- `ThetaHolomorphic.lean` exposes the complex curvature variable. It proves analyticity for `|w|<1`, a justified termwise curvature derivative, real differentiability in `q` and `t`, and a termwise series for the actual `q` derivative.
- `ThetaAngularAnalytic.lean` complexifies the same odd-cosine recurrence, proves entire analyticity in the angular polynomial variable when `|w|<1`, and justifies termwise angular differentiation. It proves actual real differentiability of `squaredValue` in all three variables appearing in `Target.criticalEquations`.
- `ThetaDerivatives.lean` records the exact first-derivative formulas for `R=4y|S|²`, connecting the target derivatives to real and imaginary products of the genuine infinite series. Higher and mixed derivative enclosures needed by the Section 4 interval proof remain to be connected.

### Arbitrary curvature profiles and actual periodic closing

- `CurvatureProfiles.lean` defines the manuscript's actual weighted positive and negative curvature products and the bilateral half-angle profile for arbitrary sequences `w : ℤ → ℂ`. Zero curvatures are permitted. Under `‖w_j‖≤R<1`, it proves `‖P_n⁺‖, ‖P_n⁻‖≤R^(n(n+1)/2)`, absolute summability, and the uniform truncation error `2R^(N(N+1)/2)/(1−R^(N+1))`. This error tends to zero uniformly in the sequence, center and angle. The full profile is jointly continuous on the bounded-curvature set, which is compact in the product topology. The constant-curvature profile is proved equal to `2 cos(x) * Theta.innerSeries q t (cos(x)^2)` when `w=q*arc(t)`.
- `CurvatureWindows.lean` defines a length `2N+1` forward block and the actual angular supremum of its centered truncated profile. Its center is explicitly at `a+N`, rather than at the start `a`; this shift is retained throughout the closing argument. It proves continuity of this finite-block energy and both inequalities transferring caps between the finite block and the full profile, with the exact Gaussian error.
- `ProfilePeriodic.lean` proves angular period `2π`, inheritance of curvature-index periodicity, and the extension of a periodic natural-number word to integer indices. Its main theorem `exists_periodic_profile_cap` is the full profile closing conclusion: for a compact set `K⊂{z:‖z‖≤R}` with `R<1`, a bilateral sequence in `K` whose profiles all obey `‖H_k(x)‖≤C<A` yields a periodic bilateral sequence in the same `K` whose actual infinite profiles all obey `‖H_k(x)‖<A`. The proof chooses the truncation depth first, invokes the independently proved compact finite-word closing theorem on the actual continuous angular supremum, then handles every integer center and every real angle using the proved periodicity. It does not assume an abstract approximation property in place of these analytic estimates.

This completes the periodic-closing step once the localized compact curvature sequence and its strict profile cap have been obtained. It does not construct that sequence from an arbitrary entire function, and it does not prove the separate spectral lower comparison for periodic profiles.

## Kernel audit and reproduction

Run from `lean/`:

```sh
python run_lake.py build Erdos513.AnalyticTransport
python run_lake.py build Erdos513.ThetaAnalytic
python run_lake.py build Erdos513.ThetaExplicitBound Erdos513.ThetaLimit
python run_lake.py build Erdos513.ThetaMinimization Erdos513.ThetaDerivatives
python run_lake.py build Erdos513.ProfilePeriodic
python run_lake.py env lean Erdos513/AnalyticAxioms.lean
```

`AnalyticAxioms.lean` audits sixty-four substantial imported and new declarations, including the theta-family, knot, pairing, full family limit, parameter continuity and differentiation, compact minimum, explicit numerical lower bound for `B`, consecutive exposed-sequence theorems, arbitrary curvature profiles, Gaussian tails, and the actual periodic-profile closing theorem. Their recorded dependencies in `analytic_axioms.txt` are only:

```text
propext, Classical.choice, Quot.sound
```

No `sorryAx`, custom axiom or native-evaluation axiom occurs in those audited declarations. The derived analytic modules contain no `sorry` or `axiom` declaration. The harmless warnings in two unchanged upstream modules concern unused simplifier arguments.

## Substantive remaining obligations for the complete sharp theorem

The work above supplies an initial analytic base. A complete formalization still needs all of the following, with the source-audit correction included.

1. **Exact critical triple completed.** `ThetaRoot.lean` proves existence by an actual quantitative Newton/Banach argument, both strict norm endpoints, and uniqueness throughout the source parameter box. Genuine joint derivatives and actual infinite-series tails are connected to the checked numerical residual/Jacobian certificates. The angular shape and periodic rigidity give uniqueness without the source cross-Hessian argument. Global optimality among all entire functions still requires the universal upper bound.
2. **Exact family value completed.** `ThetaCriticalAttainer.lean` discharges the global angular premise and identifies `bilateralNorm=activeNorm`. `ThetaRoot.criticalPoint_liminf_ratio` proves the original maximum-term/max-modulus limit inferior equals the reciprocal active value at the proved critical point. The inequality `1/A≤B` is proved; its reverse remains.
3. **Exposed-sequence bridge completed.** `ExposedSequence.lean` now proves the cofinal consecutive sequence under an eventual strict cap below `√3`, including triple-tie exclusion, active intervals, positive gaps and nonsummable logarithmic lengths. The remaining work is to connect the sharp local comparisons and their numerical certificates to this sequence.
4. **Three-knot cyclic norm theory.** All three surrogate families now have actual norm, convexity, phase-invariance, coordinate-monotonicity and Euclidean Lipschitz proofs in `SurrogateNorms`. The previously proved cyclic majorizations supply the discrete estimates. Directed full-period quadrature is now proved through actual derivatives, Fourier energy, and sample rounding. Parameter interpolation and its comparison-table connections remain.
5. **Certificate soundness and evaluation.** The complete P scalar and coupled matrix covers are proved and connected to the actual Section 6 knots by `PlateauActualKnots.plateau_bound`. The complete A1 row cover and its analytic connection prove the first bilateral bound |w_j|<0.68. The S, D, later A and K checkers remain separate work. External Python rational replays remain separate from Lean proof terms.
6. **Strict peaks, equal-gap drops and increasing-gap exclusion.** Connect the checked local inequalities to genuine consecutive active terms. In Section 9, route the same-sign `(1,2)` relation to the sparse/all-pair model, using the proved local correction; do not repeat the manuscript's incorrect AP classification.
7. **Bilateral limits and localization.** Construction from actual finite arithmetic runs is now complete, with exact coefficient products, phase gauges, compact extraction and genuine infinite caps. Attained-maximum reduction, Laurent holomorphy, radial knot interpolation including zeros, ordinary and stronger virtual-circle bounds, and the reflected-average production formula are also proved. Global phase synchronization, sector-support comparisons and the A/K localization conclusions remain.
8. **Periodic comparison completed.** `PeriodicComparison.lean` assembles the actual Gaussian-profile closing, product remainders, nonlinear tests, infinite spectral matrix positivity and complete production Fourier identities. Under the theta critical equations and parameter box, a permitted periodic perturbation staying under the active profile cap must vanish. Every permitted periodic profile reaches at least the active value. Actual closing then proves that every already localized bilateral profile cap is at least that value. No numerical or Fourier-model premise remains; the earlier construction and localization of the bilateral profile is still required. See `periodic_comparison.md`.
9. **Final assembly.** Derive the universal bounded-ratio upper theorem and the attainer's equality, then apply `B_eq_of_upper_and_attainer` (or the equivalent target-specific bridge).

These are currently missing proofs, not assertions already imported by the infrastructure. The final target must remain unproved until they are completed.

## Additional upstream material potentially reusable

The sparse checkout also contains the handwritten `Mt51aCert/` and `Mt51a/Cert/` modules. In particular, `Cert/Basic.lean` proves dyadic ordering, upward division and integer-square-root soundness, and `Cert/EnclSound.lean` proves complex/real product enclosures and Taylor enclosures for `cis` and `exp`. The coverage-tree and checker-soundness files may be useful for the new certificate layer.

Those additional modules were inspected at the API level but were **not ported or compiled** as part of this analytic closure. Their old five-mode certificate schema is different from the sharp manuscript's new three-knot multi-component and arithmetic-window schemas, so they are not a ready-made proof of the new data.

## Latest coefficient-limit addition

`CurvatureBesselLimit.profiles_capped_of_approximations` proves actual infinite-profile cap transfer and derives the Gaussian curvature radius from finite entire-function arithmetic Fourier approximations. Its positive Fejer kernels, exact unit integral, Cesaro convergence, phase/dilation invariance and Bessel estimates are proved. `LongArithmeticRuns` now discharges construction of the approximations from actual finite knots. The radial and reflected-function bridges are also complete; the sector and numerical localization comparisons remain. See `curvature_fourier_limit.md` and `curvature_runs_and_radii.md`.
