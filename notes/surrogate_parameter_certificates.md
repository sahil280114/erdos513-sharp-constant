# Section 8 parameter and sample certificate layer

Status: eight additional production modules compile with Lean 4.34.0 and pinned mathlib. Their 57 named theorem declarations have been audited: the only axioms are `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, custom axiom, or native evaluation is used as a proof.

Import endpoints:

- `Erdos513.SurrogateNormsMeanCertificates`
- `Erdos513.SurrogateNormsPhaseCertificates`

## Mathematical endpoints

`SurrogateNormsBoxInterpolation` proves the exact squared-width 1/8 affine remainder on a real interval and the additive tensor-box remainder by finite-coordinate induction. Its box theorem includes every boundary face and corner.

`SurrogateNormsCoefficientMean` defines the actual normalized circle integral of the surrogate applied to a vector polynomial. Exact finite Parseval and integration of a nonnegative square show that this functional is convex and 1-Lipschitz in the Euclidean coefficient norm.

`SurrogateNormsParameterCertificates` combines those properties with actual first and second coefficient derivatives to prove the source's fixed-row margin allowance. The supplied squared coefficient derivative bounds are converted to their actual Euclidean square-root bounds. Strict positive corner bounds survive whenever their minimum exceeds the sum of coordinate interpolation allowances.

`SurrogateNormsProductInterpolation` differentiates the actual complex product of an affine raw weight and a transported factor. The second derivative contains two mixed terms. Rescaling the parameter interval gives exactly `w² M B₂ / 8 + w D B₁ / 4`, including zero width without division by width.

`SurrogateNormsSampleBounds` proves that a directed upper root and a lower normalized correction certify the actual graph, AP, or extra two-component sample norm. The AP endpoint-magnitude gap uses an upper root for the product energy.

`SurrogateNormsRationalSamples` turns those inequalities into executable Boolean rational checkers and proves soundness. There is an explicit zero-energy branch. Acceptance is proved by exact rational comparisons, never by trusting a floating-point norm.

`SurrogateNormsPhaseCertificates` connects the existing exact Taylor enclosure kernel to genuine `exp(i*pi*t)` at a rational turn. It includes both the Taylor enclosure radius and the error in pi, using mathlib's proved 20-digit bounds. All resulting error quantities are rational.

`SurrogateNormsMeanCertificates` connects the earlier directed angular quadrature to the actual coefficient-space circle integral, proves invariance under componentwise Laurent shifts, and turns numerator/mean bounds into a directed corner margin.

## Attribution and limitations

The formulas and intended interpolation strategy are from Howe–Huffman–Kohlmeyer–Kruer, Hexagon 2611.00583v1, Section 8. The Lean implementation and the detailed analytic proofs here are newly prepared with AI assistance. Taylor enclosure code is imported from the separately attributed Apache-2.0 interval kernel derived from Tejasvi Singh Tomar's maximum-term-bound project.

These endpoints prove the semantics of sample and parameter bounds. They do **not** certify any complete S/D table by themselves. The remaining work includes connecting the original rational raw rows to transported coefficients, checking every angular sample and corner numerically inside Lean, proving the individual derivative bounds and non-row prunes, proving table coverage, and connecting the positive margins to the actual three-knot dual inequality. The full universal Erdős 513 upper bound is not established by this layer.

Machine-readable hashes and theorem counts: `surrogate_parameter_manifest.json`.
Axiom audit: `surrogate_parameter_axioms.txt`.
