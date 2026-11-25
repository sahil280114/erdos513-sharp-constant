# Actual infinite spectral series and their finite tails

These modules formalize Section 12 of Will Howe, Grant Huffman, Jensen
Kohlmeyer and Liam Kruer, *The sharp constant in the Erdős maximum-term
problem*, [Hexagon2611.00583v1](https://hexagonmath.org/2611.00583v1).
The new Lean work was prepared with AI assistance. The source mathematics
retains its original attribution.

## Shared polynomial definitions

`SpectralPolynomials.lean` defines the angular cosine and sine recurrences,
the two half-angle frequency polynomials, the usual Chebyshev recurrence,
and the weighted coefficients `pCoeff`, `sCoeff`, and `kCoeff`.

The angular identities are proved from the addition formulas. On `0≤y≤1`,
the square-root expressions used in the finite certificate are exactly
the cosine and sine of `(2n+1) arccos(sqrt(y))`. Consequently their absolute
values are at most one.

On `-1≤X≤1`, the frequency bounds are proved for every natural index:

\[
|C_r(X)|,|S_r(X)|\le2r+1,\qquad |T_r(X)|\le1,
\]
\[
|P_n(X)|,|S_n^\sharp(X)|\le(n+1)^3,\qquad
|K_n^\sharp(X)|\le(n+1)^6.
\]

The two half-angle identities are stated after multiplication by the
half-angle sine or cosine. They therefore remain valid when those factors
vanish; division or exclusion of endpoint frequencies is unnecessary.

## Actual sums and errors

`RawSpectral.lean` defines seven kinds of complex series. With
`T_n=n(n+1)/2`, `J_n=2n+1`, angular values `c_n,s_n`, and the frequency
coefficients above, their summands are:

| Kind | Summand |
| --- | --- |
| `H` | `2 w^T_n c_n` |
| `Hp` | `-2 J_n w^T_n s_n` |
| `U` | `2 w^(T_n-1) c_n P_n` |
| `V` | `2 w^(T_n-1) s_n S_n^sharp` |
| `Up` | `-2 J_n w^(T_n-1) s_n P_n` |
| `Vp` | `2 J_n w^(T_n-1) c_n S_n^sharp` |
| `Zraw` | `w^(T_n-2) c_n K_n^sharp` |

Natural subtraction is used in the exponents. The otherwise problematic
low-index `U,V,Up,Vp` terms vanish because their weighted coefficients vanish;
the `Zraw` terms at indices zero and one vanish for the same reason.

`full` is the actual infinite sum, `finitePart` is the sum over `n<9`, and
`error` is **their difference**. Under `|w|≤153/500`, `X∈[-1,1]`, and
`y∈[0,1]`, all seven series are proved summable. Their terms are dominated by

\[
a_n=2(n+1)^6(2n+1)^2(153/500)^{T_n-3}.
\]

`SpectralTail.lean` proves the geometric ratio bound from index nine onward,
and the exact infinite inequality

\[
\sum_{n\ge9}a_n<10^{-12}.
\]

`RawSpectral.norm_error_lt` applies this to the actual complex tail.
`error_coordinates` bounds both its real and imaginary coordinates by the
same strict allowance. The finite raw-sum identification is now proved, and the actual spectral
certificate uses these genuine errors. The error bounds
are theorems about the convergent series, not assumptions on new variables.

The same scalar argument proves all six infinite variation budgets in the
source: `13/5`, `91/10`, `34`, `211/100`, `111/10`, and `161/50`.
The product-remainder modules separately establish the product estimates
to which those constants are applied.

## Analytic interpretation

`full_H_eq_profile` identifies `H` with the actual constant-curvature
bilateral profile. `norm_curvature_le` supplies the radius hypothesis for
`w=q*Theta.arc(t)` throughout the source's q box.

`RawSpectralAnalytic.lean` proves termwise angular differentiation using a
summable bound on the derivatives, rather than differentiating an unproved
formal series. Its application theorems identify `Hp` as the angular
derivative of the actual constant-curvature profile, `Up` as the derivative
of the Fourier cosine series, and `Vp` as the derivative of the Fourier
sine series. The corresponding value identities for `U` and `V` are also
proved.

## Remaining boundary

These results establish the raw infinite expressions, their finite error
allowances, and their first angular derivatives. `RawSecondDerivative` now
also establishes the actual base second derivative and its tail. The finite
graph identification and actual matrix positivity are complete. They do not by themselves
prove the cyclic Fourier decomposition of the perturbation's quadratic
mean, the final periodic-profile comparison, or the universal sharp bound.
The finite graph identification is tracked separately in
`spectral_formalization.md`. The complete target remains unproved until
all those links and the earlier global reduction are discharged.
