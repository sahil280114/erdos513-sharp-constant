# Actual arithmetic runs and radial bilateral profiles

This is new AI-assisted formalization of Section 11 of Howe, Huffman,
Kohlmeyer and Kruer, *The sharp constant in the Erdős maximum-term problem*,
Hexagon 2611.00583v1. The mathematical constructions and intended use retain
that attribution. The exact Lean proof decomposition is new work.

## The finite-to-bilateral construction is complete

`LongArithmeticRuns.exists_bilateral_of_arithmetic_runs` takes an actual entire
function and arbitrarily long arithmetic runs of genuine double maximum-term
knots with cap `M ≤ C μ`, where `C² < 3`. The starting index, step and radii may
depend on the run. It proves existence of a bilateral curvature sequence with

\[
|w_j|\le\sqrt{C^2-2}<1,\qquad |H_j(x)|\le C
\]

at every center and real angle. There is no coefficient-approximation premise
in this endpoint. `exists_bilateral_of_constant_exposed_gap` supplies the same
conclusion directly from an eventually constant exposed gap.

The proof uses exact finite product identities, invariance under radial Taylor
scaling, actual phase gauges, compactness of the countable product of closed
unit disks, Bessel bounds and positive Fejer kernels. Zero entries of the
limiting curvature sequence are allowed. Finite nonzero hypotheses concern
only coefficients inside the stipulated exposed run.

Files: `CurvatureCompactLimit`, `ArithmeticCoefficientCurvature`,
`FiniteArithmeticWindow`, and `LongArithmeticRuns`, with the previously proved
Fourier and product modules as dependencies.

## Attained maximum reduction

`CurvatureMaximum.exists_attained_maximum` translates a genuine capped model
toward its curvature supremum and extracts a limit attaining that supremum at
zero. The actual infinite profile caps persist by their joint continuity. The
new model belongs to the shift-orbit closure, so closed constraints persist;
the coordinate version is provided explicitly for disks and annular sectors.

## Radial functions and ordinary virtual circles

`CurvatureLaurent` constructs two entire power series from the actual triangular
products and combines them into a Laurent function on the punctured plane.
It proves its unit-circle identification with the existing half-angle profile
and the exact adjacent-knot relation

\[
H_k(z)=zH_{k+1}(w_kz).
\]

`CurvatureRadial` applies the complex maximum modulus principle between adjacent
knots. If a curvature vanishes, the outward Laurent tail vanishes exactly and
the argument applies on a disk. Thus no omitted division-by-zero or informal
limiting step is needed.

For a left-oriented profile `L_k(z)=H_k(z)/z`, it proves at every integer depth
`d ≥ 0` and every unit `z` that

\[
\left|R^{d(d+1)/2} L_k(R^d z)\right|\le C.
\]

This is the full infinite function used by the ordinary virtual-circle rows.

## Stronger corrected rows

`CurvatureKnotTransport` proves exact finite transport across any number of
nonzero spacings. If all curvature moduli lie in `[m,R]` and
`R^(n+1) ≤ m^n`, its endpoint `norm_virtualLeft_le_product` bounds the depth
`n+1` evaluation by `C` times the modulus of the individual outward product
divided by `R^(n(n+1)/2)`.

`CurvatureVirtualTwo` handles the earlier, weaker lower bound by proving the
exact factor `max(R, |w_(k−1)|/R)`. With `R=8/25` and `m=1/10`, it proves the
source's additional slack `3/400 = 0.0075` by exact rational arithmetic.

## The reflected average

`CurvatureReflection` interchanges the two actual outward tails and preserves
the profile cap. `CurvatureSymmetric` constructs the reflected average of the
adjacent normalized profiles, identifies its actual outward mean coefficients,
and proves the ordinary virtual-circle cap for that average. Its series
identity retains the phase relation `w_(k−1)=x ξ²`, including `x=0`.

## Remaining boundary

These results do not prove the numerical A/K exclusions, their sector-support
evaluations, global phase synchronization, or the final localization disk.
They provide actual analytic inputs for those still unfinished comparisons.
The unrestricted inequality `B ≤ 1/A` and complete sharp target remain unproved.
