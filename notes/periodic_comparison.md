# Complete local periodic comparison

## Exact result

`lean/Erdos513/PeriodicComparison.lean` proves the local periodic comparison
in Section 12 of Howe–Huffman–Kohlmeyer–Kruer, *The sharp constant in the
Erdős maximum-term problem*, [Hexagon 2611.00583v1](https://hexagonmath.org/2611.00583v1).
The source theorem and constants retain their attribution. The Lean work was
prepared with AI assistance.

Suppose `(q,t,y)` lies in the source's stated parameter box and satisfies the
three genuine critical equations in `Target.criticalEquations`. Set
`w=q*Theta.arc(t)` and `A=Theta.activeNorm(q,t)`.

For every positive integer period and every complex cyclic sequence `v` with
`|v_k|≤101/4000`, the theorem proves that some actual infinite profile satisfies
`|H_k(x)|≥A`. It also proves rigidity: if every actual profile is at most `A`,
then every `v_k` is zero.

The theorem does not assume Fourier formulas, matrix positivity, remainder
bounds, derivative identities, angular window estimates, or an amplitude bound.
Those are proved dependencies. The perturbed radius is automatic:
`0.2804+0.02525=0.30565<153/500`.

## Production proof chain

1. The ordered-product expansions and actual infinite series give all first,
   second and third remainder estimates, including real angular derivatives.
2. The weight and two angular-window certificates are connected to the actual
   infinite `H,Hp,Hpp` expressions and their proved tails.
3. The actual critical equations imply stationarity at the active angles and
   cancellation of the complex mean first variation.
4. The three pointwise Taylor tests give upper bounds at `0,a,−a`, with each
   interior sign handled separately. No evenness of perturbed profiles is used.
5. The actual averaged tests bound their weighted quadratic part by at most
   `0.975279` times the spatial mean-square deviation.
6. `CyclicFourier.weightedQuadraticMean_eq_fourierEnergy` identifies that exact
   production quantity with the actual infinite spectral energy. It includes
   every positive period, repeated shifts, zero and self-opposite frequencies.
7. The kernel-checked spectral matrices and Parseval bound the same quantity
   below by `(4/3)` times the spatial mean-square deviation. The two inequalities
   force that deviation to be zero. The constant profile attains its active
   value at angle zero.

The base amplitude cap `171/100` is independently proved throughout the full
q,t box in `UniformBaseCap.lean`. It follows from the already proved Section 3
rational example and the genuine profile Lipschitz bound `13/5`. Thus it does
not depend on existence of the exact theta minimizer.

## Bilateral consequence

`PeriodicCyclicClosing.lean` converts the earlier actual periodic closing result
into the precise finite cyclic convention of the Fourier proof. It retains the
compact intersection of the radius and deviation disks.

`PeriodicComparison.localized_bilateral_cap_ge` states: if a bilateral curvature
sequence lies in the closed localization disk
`|u_j−(-0.191206+0.204897 i)|≤1/40`, and every actual profile has norm at most `C`,
then `A≤C`. A strict smaller cap would produce a finite cyclic sequence with a
strict smaller cap, contradicting the proved periodic theorem.

This is the complete Section 12 implication from a localized bilateral profile.
It does not establish that an arbitrary entire function produces such a profile.

## A shorter uniqueness route

`ThetaCriticalUniqueness.lean` derives uniqueness of the critical curvature
parameters from the periodic rigidity. If two critical candidates each have
their global angular maximum at their equal active values, compare their norms
and use the smaller one as a constant perturbation of the larger. The parameter
box has diameter below `101/4000`, so rigidity forces equal curvatures. The
rational curvature parametrization is proved injective for positive radius.

Adding injectivity of the angular derivative on `[0.633,0.643]` yields equality
of the complete triples. `ThetaAngularShapeActual.lean` now discharges both
angular premises using the genuine differentiated infinite series and all 35
kernel-checked sign leaves. This route avoids the manuscript's separate
cross-Hessian uniqueness argument. `ThetaRoot.lean` proves existence by a
quantitative Newton/Banach argument and supplies both strict norm endpoints.

## Scope and verification

The complete target `Target.SharpMaximumTermTheorem` remains unproved. Missing
work includes the remaining local exclusion and localization certificates,
construction of bilateral approximations from exposed runs, and the global
reduction for arbitrary entire functions. Exact root existence and the required
norm enclosure are now proved.

The authoritative whole-project build and axiom count is
`notes/build_verification.json`. Reproduce it with
`python scripts/verify_project.py`. It checks the imported source closure,
the pinned dependencies, original-source integrity and every transitive project
theorem's axioms. Only `propext`, `Classical.choice` and `Quot.sound` are accepted.
