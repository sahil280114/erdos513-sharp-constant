# Exact angular quadrature and directed allowances

## Status

`Erdos513.SurrogateNormsDirectedQuadrature` and its six new production modules compile in a normal Lake build (3579 jobs). Their 61 theorem declarations pass the separate axiom audit using only `propext`, `Classical.choice`, and `Quot.sound`. The audit and source hashes are in `surrogate_quadrature_axioms.txt` and `surrogate_quadrature_manifest.json`.

The actual angular inequality from Section 8 is proved, including independently chosen integer shifts in each component. This does not yet certify the thousands of S/D rows: their concrete rounded values, roots, transport coefficients, parameter interpolation bounds, pruning rules, and box coverage must still be connected and checked.

## Mathematical endpoint

Let c(j,a) be finite complex coefficients with integer frequencies n(j,a). Assume the frequency residues modulo J are distinct within each component. For every one of the proved magnitude norms, and every integer component shift s(j), Lean proves

\[
\frac1{2\pi}\int_0^{2\pi}\Psi(P(e^{i\theta}))\,d\theta
\le \frac1J\sum_{k\in\mathbb Z/J\mathbb Z}
\Psi(P(e^{2\pi i k/J}))
+\frac{(2\pi/J)^2}{12}
\sqrt{\sum_{j,a}|c(j,a)|^2(n(j,a)-s(j))^4}.
\]

The no-aliasing hypothesis is discharged by `injective_mod_of_span` whenever distinct integer frequencies lie in an interval of width less than J. Negative frequencies and independently shifted components are included.

## Proof architecture

1. `SurrogateNormsInterpolation` proves an exact vector Green identity by integration by parts and the fundamental theorem of calculus. It obtains the genuine affine remainder bound D*s*(1-s)/2 and its uniform D/8 consequence.
2. `SurrogateNormsQuadratureCore` proves convex Lipschitz trapezoid bounds with the exact integrated constant 1/12.
3. `SurrogateNormsFiniteGrid` bundles all grid samples into one finite Euclidean space. The average of the component norms has the exact Euclidean Lipschitz constant sqrt(J)/J. A root-mean-square second-derivative estimate therefore gives the required average error, without introducing a larger pointwise derivative bound.
4. `SurrogateNormsGridFourier` proves actual scalar derivatives of the shifted character sums, discrete Parseval for arbitrary injective frequency maps, the exact fourth-moment second-derivative energy, and cyclic endpoint matching.
5. `SurrogateNormsAngularQuadrature` identifies these samples with the original finite Laurent polynomials, regroups their integrals into the full circle integral, and proves component monomial-shift invariance.
6. `SurrogateNormsDirectedQuadrature` propagates actual coefficient/root perturbations through the proved Lipschitz estimate, replaces 2π by the rational upper bound 44/7, and gives a reusable soundness theorem for directed sample ceilings and spectral-energy ceilings.

The graph, AP, and extra norms are all usable through the shared `MagnitudeNorm` interface. `graphMagnitudeNorm` completes this interface for arbitrary graph kernels with entries in [0,1] and weights between 0 and 1/4.

## Directed certificate interface

`directed_angular_quadrature_bound` accepts genuinely proved sample bounds U(k), Euclidean errors e(k), and a nonnegative D whose square bounds the shifted spectral energy. It proves the upper bound

\[
\frac1J\sum_k(U(k)+e(k))+
\frac{(44/(7J))^2 D}{12}.
\]

`polynomial_rounding_error` proves the coefficient/root error allowance directly from unit exact phases, coefficient errors, and root errors. The multiplier for each rounded coefficient uses the sum of the absolute real and imaginary parts, which can be evaluated rationally. No approximate numerical value is trusted by these theorems.

## Attribution

The angular rule, numerical constants, and use in the sharp-constant proof come from Howe–Huffman–Kohlmeyer–Kruer, *The sharp constant in the Erdős maximum-term problem*, Hexagon2611.00583v1, Section 8. The finite-Hilbert-space organization of its proof and the Lean implementation were prepared with AI assistance at the user's request. The result is an independently checked dependency of the intended full formalization, not a claim that the full sharp theorem or S/D certificate families are complete.
