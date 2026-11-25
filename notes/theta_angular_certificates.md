# Section 4 angular shape: complete derivative certificates

The import `Erdos513.Certificates.ThetaAngularInfinite` proves all seven
angular derivative signs for the **actual infinite function**
`Theta.squaredValue q t y`, throughout the original parameter rectangle

\[
q\in[0.28010,0.28040],\qquad t\in[0.43450,0.43472].
\]

Every decimal here denotes an exact rational. The main full build and selected
axiom audit passed. These results are a completed part of Section 4; they do
not by themselves establish existence of a solution of the three critical
equations or the final Erdős 513 theorem.

## Proven inequalities

| Angular range | Actual conclusion | Kernel-checked leaves |
|---|---|---:|
| `[0,62/100]` | `0 < deriv (squaredValue q t) y` | 10 |
| `[62/100,66/100]` | `deriv (deriv (squaredValue q t)) y < 0` | 1 |
| `[66/100,86/100]` | `deriv (squaredValue q t) y < 0` | 16 |
| `[86/100,90/100]` | `0 < deriv (deriv (squaredValue q t)) y` | 1 |
| `[90/100,1]` | `0 < deriv (squaredValue q t) y` | 5 |
| `{633/1000}` | `0 < deriv (squaredValue q t) (633/1000)` | 1 |
| `{643/1000}` | `deriv (squaredValue q t) (643/1000) < 0` | 1 |

The public theorem names in namespace
`Erdos513.Certificates.ThetaAngular` are `first_positive_left`,
`second_negative_central`, `first_negative_middle`, `second_positive_right`,
`first_positive_right`, `first_positive_at_left`, and
`first_negative_at_right`. The generic endpoint is
`actual_signed_derivative`.

## Connection to the infinite series

`ThetaAngularJets.lean` defines the first two differentiated odd-cosine
recurrences and proves they are the true complex polynomial derivatives.
Local uniform convergence of the holomorphic series justifies both termwise
angular derivatives. Its endpoints include
`squaredValue_deriv_hasDerivAt`, `firstSquared_eq_deriv`, and
`secondSquared_eq_deriv`.

For `S = innerSeries q t y`, the checked formulas are

\[
R_y=4|S|^2+8y\Re(S_y\overline S),
\]

\[
R_{yy}=16\Re(S_y\overline S)
+8y\bigl(\Re(S_{yy}\overline S)+|S_y|^2\bigr).
\]

The finite graph uses terms `n=0,...,8` of each of `S`, `S_y`, `S_yy`.
The omitted complex series are bounded independently using Cauchy's estimate
on the unit circle about the real angular parameter. For `0≤y≤1`, each of
the three polynomial jets has norm at most `2·11^n`. For `|w|≤3/10`, their
common majorant is

\[
m_n=2\,11^n(3/10)^{T_n}.
\]

For `n≥9`, `m_(n+1)≤m_n/2`, and the full tail is at most
`2*m_9 = 4·11^9·(3/10)^45`, approximately `2.78645·10^-14`.
Lean proves this is strictly below `10^-8`. Both actual real and imaginary
remainders therefore satisfy the independent coordinate error allowance
used by the finite graph.

`ThetaAngularIdentity.lean` proves all graph formulas equal the named finite
mathematical sums and the displayed derivative expressions. It contains
595 checked local node equations, 74 complex-power coordinate identities,
27 polynomial identities, six finite-series coordinate identities, and the
final derivative formula identity. `ThetaAngularInfinite.lean` substitutes
the **actual** remainders and removes every independent-error premise.

## Finite verification

The graph has 595 real instructions, 11 inputs, and one reciprocal witness.
Its 35 leaves check 20,825 node transitions, 35 reciprocal witnesses, 385
input-range enclosures, and 35 strictly positive output tests. A separate
Lean proof shows the closed leaf intervals cover each of the seven required
ranges. Shared endpoints are covered, including `y=0` and `y=1`.

The smallest generated output lower bound was approximately `0.0105875`.
This is a summary of the exact integer certificate data; the mathematical
theorems use the checked rational inequalities themselves.

All finite acceptance claims use `decide +kernel`. There is no `sorry`,
custom axiom, `native_decide`, or skipped kernel type check in this chain.
The selected endpoint audit reports only `propext`, `Classical.choice`, and
`Quot.sound`, with the simplest leaf reduction depending only on `propext`.

## Reproduction

From `lean/`:

```sh
python run_lake.py build Erdos513.Certificates.ThetaAngularInfinite
python run_lake.py env lean Erdos513/Certificates/ThetaAngularAxioms.lean
```

The untrusted generators are `scripts/certificates/generate_theta_angular.py`
and `scripts/certificates/emit_theta_angular.py`. Proposed exact data are in
`data/theta_angular/graph.json` and `data/theta_angular/cover.json`. The bounded
two-worker leaf build driver is
`scripts/certificates/build_theta_angular_leaves.py`.

Logs include `logs/theta_angular_leaf_builds.json`,
`logs/theta_angular_infinite_build.log`, and
`logs/theta_angular_axioms.log`. The companion manifest records file hashes.

## Additional radial bounds

The separate compiled module `ThetaGlobalBounds.lean` proves the actual
Section 4 radial exclusions:

\[
\|B(q,t)\|_\infty^2\ge2+2q^2,
\]

\[
0<q\le1/8\implies\|B(q,t)\|_\infty\ge110/63,
\qquad
7/10\le q<1\implies\|B(q,t)\|_\infty^2\ge149/50.
\]

The large-radius inequality follows from four genuine Taylor coefficients at
the candidate entire function's cofinal maximum-term knots, the proved
Bessel inequality, and the proved knot limit. The small-radius inequality
evaluates the actual infinite constant-curvature profile at zero and uses
its Gaussian tail bound. These statements do not assert global localization
inside the small parameter rectangle.

## Attribution

The original mathematical problem, formulas, seven sign ranges, and intended
angular-shape argument are from Howe–Huffman–Kohlmeyer–Kruer,
*The sharp maximum-term problem for entire functions*, Hexagon 2611.00583v1,
Section 4, supplied under CC BY 4.0. This work adds an independently checked
Lean formalization and a Cauchy-estimate tail argument. New formalization was
prepared with AI assistance at the user's request and follows the project's
Apache 2.0 source license. The existing imported interval and analytic
infrastructure retains its separate attribution and notices.
