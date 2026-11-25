# Actual bilateral localization through Table A4

`ArithmeticLocalizationA4.exists_model` starts with any bilateral curvature
sequence bounded by a positive constant below one, whose actual infinite
profiles are capped at C <= 85459/50000. It produces either that sequence or
its one common complex conjugate, preserving the original cap C, such that
every curvature has modulus greater than 1/10 and at most 8/25, and has a
phase representation |w_j| chi(t_j)^2 with 3/5 <= t_j <= 1.
The preceding A2 theorem gives the strict upper bound |w_j| < 8/25.

## Completed chain

- A1: actual Fourier coefficients, Bessel energy, neighboring-product
  estimates, six-term expansion, infinite tail and the complete exact row
  cover give |w_j| < 17/25.
- A2: the supremum of curvature moduli is attained in a shift-orbit limit.
  Exact two-circle expansions and the sharper infinite tail connect the
  1,564-leaf certificate to that limit, proving |w_j| < 8/25 everywhere.
- A3: the fixed-radius expansion includes zero central modulus. Its complete
  394-leaf cover puts all curvatures in the two conjugate sectors
  Re(w_j) <= -(161/289)|w_j|.
- Phase synchronization: actual even and odd parts at the two angles +/-pi/6
  exclude neighboring imaginary parts of opposite weak signs, including zero.
  Integer induction then puts all imaginary parts in one strict half-plane.
  The original cap is preserved by the single common conjugation.
- A4: actual outward products obey the required product-sector constraints.
  Exact support bounds and positive row moments connect the complete A4 cover
  to the actual profiles, proving |w_j| > 1/10.

## Geometric and analytic details

The annular-sector support formula has a proved pointwise upper property,
attainment, convexity, and Lipschitz constant one. The proofs use planar
coordinates and conic decompositions. Sector propagation for finite curvature
products uses a list of the actual factors and positive cross products of
the intermediate endpoint powers; no unproved choice of complex argument is
used. Actual product norms have both the lower m^T and upper R^T bounds.
The normalized reflected coefficient is the mean of the two genuine outward
products, so its support bound follows by linearity even for an annulus.

The phase-synchronization estimate Re(u^2 v) <= (R/c) Im(u)^2 is proved by
completing a square. Its hypotheses are |v| <= R and Re(v) <= -c|v|. This
replaces the source's inverse-trigonometric derivation. The even-tail allowance
is slightly enlarged to R^6 + 2R^15/(1-R^6); the complete exact rational
contradiction still has positive slack greater than 0.00318.

## Attribution and remaining scope

The localization strategy, original angular rows, parameter windows, and
sharp-constant argument are due to Will Howe, Grant Huffman, Jensen Kohlmeyer,
and Liam Kruer, Hexagon2611.00583v1. The algebraic phase estimate, conic support
proofs, finite-factor sector propagation, and exact formal certificate
implementation are new proof choices prepared with AI assistance at the
user's request. The original attribution is retained.

Tables A5 onward and K still need their complete analytic connections and/or
exact certificates. The full S/D covers and remaining global gap exclusions
are also unfinished. This stage does not prove the universal upper bound
B <= 1/A and is not a prize-ready formalization.
