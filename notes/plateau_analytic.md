# Section 6 analytic plateau branch

This formalization follows Section 6 of Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, *The sharp constant in the Erdős maximum-term problem*, Hexagon 2611.00583v1. The original authors retain credit for the theorem, construction, constants, and inequalities. The Lean implementation, the Toeplitz determinant route to the Schur inequalities, and the associated proof engineering were prepared with AI assistance at the user's request.

## Verified components

The twelve modules listed in `plateau_analytic_source_manifest.json` are frozen for the current checkpoint. `PlateauAnalyticAxioms.lean` checks 88 explicit theorem endpoints; all depend only on `propext`, `Classical.choice`, and `Quot.sound`. The complete project audit is separate.

- **Actual root-of-unity projection.** `PlateauResidueProjection` defines the finite root-of-unity projection of a continuous circle function, proves continuity and periodicity, proves that its Fourier coefficients are exactly the selected arithmetic subsequence, and derives the Euclidean cap for two distinct residue classes from finite cyclic Parseval. `PlateauEntireProjection` specializes this to the actual normalized restriction of an entire function and its scaled Taylor coefficients, including negative indices and their automatic vanishings.
- **Actual vector multiplier compression.** `PlateauFourier` proves the integral polynomial energy identity, convolution identity, and Bessel bound. `PlateauAnalyticCompression` identifies the actual output coefficients with the source's 8 by 3 real matrix. It derives its operator bound, positive semidefinite cap matrix, and all seven nonnegative principal minors from a genuine continuous two-component pointwise cap.
- **Schur inequalities with no Schwarz-Pick premise.** `PlateauSchur` derives the source inequalities from positive semidefinite 3 by 3 and 4 by 4 scalar Toeplitz cap matrices. Exact determinant identities recover `xi(c)^2 ≤ 1` and `|u-c2(c)| ≤ r0*(1-xi(c)^2)`. This is a new formal proof route to the original inequalities.
- **Parameter restrictions.** `PlateauParameterBounds` proves the exact interval `-2*A0+ell ≤ c ≤ -ell`, `ell = 343889/1214100`, the bound `x < .91` from source energy, and `beta < .97` from the three retained coefficient energies.
- **Actual infinite tail estimate.** `PlateauFourierExpansion` proves pointwise Fourier inversion for summable coefficients of continuous periodic profiles. `PlateauTailEnergy` derives every finite transported tail energy bound from actual two-component Bessel. `PlateauWeightedTail` proves convergence and the infinite Cauchy-Schwarz estimate with the exact geometric factor `x^6/(1-x^2)`.
- **Complete scalar certificate connection.** `PlateauScalarTransport.x_gt_lower_of_boundary_profiles` derives `x > .41` from actual continuous profiles, their cap, analytic Fourier support, initial coefficients, and coefficient transport. It evaluates the actual boundary function at `(3+4i)/5`, derives the scalar tail inequality, proves the required monotonicity through `PlateauRadialMonotonicity`, and applies the complete kernel-checked P certificate. No Schur, Parseval, tail, or numerical-test premise is left to the caller.

## Remaining connection

The full three-knot plateau theorem is not yet established by these files alone. Its remaining inputs are the simultaneous phase gauges, real coefficient averaging, and negative-frequency deletion construction from actual entire-function maximum-term knots, with the exact deletion cost and positive radial transport. The separate Gram exclusion checker and the final assembly are developed in later modules. These verified partial components do not constitute the complete universal sharp bound or a complete prize submission.

## Entry imports

Importing the following includes the twelve frozen modules:

```lean
import Erdos513.PlateauScalarTransport
import Erdos513.PlateauEntireProjection
import Erdos513.PlateauAnalyticCompression
```
