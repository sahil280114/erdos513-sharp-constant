# Section 8 surrogate norm properties

## Status

The actual graph, arithmetic-progression, and extra two-component formulas in Section 8 of Howe–Huffman–Kohlmeyer–Kruer, *The sharp constant in the Erdős maximum-term problem*, Hexagon2611.00583v1, have now been proved to be norms in Lean, with the precise Euclidean difference estimate required for interpolation. These results discharge the norm-property assertions; they do not by themselves prove the quadrature rules, the three-knot exclusion certificates, or the full sharp theorem.

The single import `Erdos513.SurrogateNorms` includes all eleven production modules. Its normal Lake build passed (3195 jobs). `SurrogateNormsAxioms.lean` audits 143 theorem declarations in these modules; `surrogate_norms_axioms.txt` records their standard-axiom dependencies. `surrogate_norms_source_manifest.json` records source hashes. No proof placeholders, custom axioms, native evaluation, or external convexity oracle are used.

## Graph formulas

For a finite real kernel with entries in [0,1], define

\[
S(x)=\sum_i x_i^2,\qquad
P_A(x)=\frac12\sum_{i,j}A_{ij}x_i^2x_j^2,
\]

and

\[
\Psi_{\eta,A}(z)=\sqrt{S(|z|)}-
\frac{\eta P_A(|z|)}{\sqrt{S(|z|)}^3},\qquad0\le\eta\le\tfrac14.
\]

The symmetric zero-one adjacency kernel represents an unordered edge set exactly. The general proof does not need kernel symmetry.

The proof establishes the homogeneous tangent Hessian bound, projects out the radial direction without division, calculates the genuine first and second derivatives along affine lines, and proves continuity at zero. It then proves convexity and coordinate monotonicity on nonnegative magnitudes. The complex triangle inequality follows from those two properties and componentwise triangle inequalities.

Key endpoints are `complexSurrogate_add_le`, `complexSurrogate_eq_zero_iff`, `complexSurrogate_phase`, `convexOn_complexSurrogate`, and `abs_complexSurrogate_sub_le_euclidean`.

Concrete complete-graph formulas for two and three components and the three-component star formula are identified in `SurrogateNorms.lean`. All source weights (1/5, 1/4, and 21/125) lie in the proved parameter range.

## Arithmetic-progression formula

Coordinate 0 is the middle magnitude x; coordinates 1 and 2 are endpoint magnitudes y,z. The exact correction is

\[
P(x,y,z)=y^2z^2/4+x^2(y-z)^2/16.
\]

The finite algebra proves the source's Hessian bound

\[
D^2P[p][v,v]\le\frac{15}{16}S(p)S(v)
\]

on nonnegative magnitude vectors, with arbitrary real directions. Two elementary sum-of-squares identities prove the required two-variable Hessian estimates. The full normalized-radical Hessian numerator is then nonnegative after the same radial projection argument used for the graph case. The first directional derivative is nonnegative in every nonnegative direction.

`apMagnitudeNorm` packages the proved properties of the actual expression. `complexAP_formula` identifies the resulting complex function exactly; `ap_norm_properties` combines positivity, separation, triangle inequality, complex homogeneity, real convexity, and the Euclidean difference bound.

## Extra two-component formula

For the exact source parameters eta=1/4 and zeta=15/64, the function is

\[
\Psi(x,y)=\sqrt{x^2+y^2}-\frac{x^2y^2}{4(x^2+y^2)^{3/2}}
-\frac{15x^4y^4}{64(x^2+y^2)^{7/2}}.
\]

The formalization uses a direct positive polynomial factorization of the genuine Hessian instead of the paper's equivalent trigonometric integral representation. For direction (u,v), away from zero,

\[
D^2\Psi(x,y)[(u,v),(u,v)]
=\frac{(xv-yu)^2\left(32x^8+188x^6y^2+1257x^4y^4+188x^2y^6+32y^8\right)}
{64\sqrt{x^2+y^2}^{11}}\ge0.
\]

The x-gradient numerator is

\[
x(64x^8+272x^6y^2+429x^4y^4+148x^2y^6+32y^8),
\]

with denominator \(64\sqrt{x^2+y^2}^{9}\); the y-gradient is obtained by exchanging x,y. These exact identities are proved by differentiation, denominator clearing, and ring identities. They immediately prove coordinate monotonicity on nonnegative magnitudes. Continuity at zero follows from proved upper and positive lower bounds.

`extraMagnitudeNorm` packages the actual formula. `complexExtra_formula` identifies its complex version, and `extra_norm_properties` combines the complete norm and Euclidean difference assertions.

## Shared lifting principle and attribution

`MagnitudeNorm` packages explicitly proved real magnitude properties, and its lifting lemmas establish the corresponding complex norm properties. Both AP and extra instances prove every field from their defining expressions; no instance is assumed.

The formulas, parameter choices, interpolation purpose, and sharp-constant program belong to the original four authors. The Lean implementation, reusable lifting layer, and direct polynomial proof for the extra formula were prepared with AI assistance at the user's request. These are formal proof choices and should not be described as a new solution of Erdős 513.
