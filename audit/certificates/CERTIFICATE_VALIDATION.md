# Independent validation of the theta minimax and equal-gap certificates

**Status: all assigned finite certificate checks pass.** This report covers Sections 3–4 and the angular/interpolation part of Section 10 of Howe, Huffman, Kohlmeyer and Kruer's manuscript, [Hexagon 2611.00583v1](https://hexagonmath.org/pdf/2611.00583v1). It records an independent translation of the printed formulas, using the authors' numerical data where Table D supplies test rows. It does not constitute a Lean formalization or an independent verification of every analytical step of the manuscript.

## Section 3: the explicit rational norm bound

`verify_section3.py` reconstructs the Gaussian-integer polynomial from the printed rational q,t and recurrence for S_n. It checks all 18 Bernstein coefficients on each of the 12 printed dyadic cells, using exact integer comparisons after clearing denominators. The cells exactly partition [0,1].

All 216 comparisons pass. The minimum normalized Bernstein slack is approximately 8.410522714662024e−9. This decimal is displayed only after the exact inequality is established. The independent coefficient-list SHA256 is:

```
57ca88ca4cc2bd0e83666c8e7d78a1e4bb89a2a5d81215945726be706bf0ac85
```

The exact tail inequality also passes: 2q^45/(1−q^10)<10^−20; its numerical value is approximately 2.759926573257357e−25. The final exact comparison is U+10^−20<1.70917143.

## Section 4: the three global parameter covers

`verify_section4_covers.py` independently reconstructs the Chebyshev test polynomials, exact rational center values and first derivatives, Hessian bounds, two convex-combination tests, and binary subdivision. Ordinary floating point is used only to propose a rational angular test point. Every rejected box is certified by an exact rational lower-bound comparison, so the correctness of the cover does not depend on the numerical sampler finding an actual maximizer.

| Cover | Rejected | Kept | Maximum depth | Smallest certified squared margin, displayed numerically |
|---|---:|---:|---:|---:|
| Both phase arcs, threshold 1.70919 |149|2|15|3.5830420416581576e−5|
| B1, threshold 1.70917142 |75|0|18|4.728327368872151e−9|
| B1, threshold 1.70917143 |73|6|19|6.066032927641137e−9|

Every count agrees with the manuscript, and all three printed lower margins are exceeded. The resulting certified norm enclosure is 1.70917142<A_*<1.70917143.

## Section 4: angular and parameter derivatives

`verify_section4_derivatives.py` uses integer endpoints rounded outward on the 2^60 grid. It independently differentiates the truncated complex sum through order 2 and adds the stated tail allowance before constructing derivatives of the real squared norm.

All seven printed angular sign margins are certified on the full fixed (q,t) rectangle. The leaf counts are 8, 1, 16, 1, 5, 1, 1. Our stopping rule refines until the printed positive margin is attained; because the algebraic evaluation order differs, this is not a claim to have reconstructed the authors' exact execution trace. The two active branches have the stated derivative signs, and the restricted Hessian has rigorous lower endpoint

```
21783704519419137669 / 1152921504606846976
```

which is approximately 18.894351811789225 and exceeds both 18.7552 and 18.75.

The tail check uses the displayed majorant. For n≥9, each of the polynomial ratios (T_(n+1)+1)/(T_n+1) and (n+1)/n is at most 2. Hence the ratio of consecutive majorant terms is at most 112(3/10)^10<1/2. Twice the first majorant term is approximately 6.538670956921496e−10<10^−8. The numerical comparisons are exact rational comparisons in the script.

## Section 10: all Table D angular and interpolation comparisons

`verify_d_rows.py` merges the five source JSON parts in memory. It reconstructs coefficient transport, known anchors, pivot cancellation, the phase column, quadrature, and the mixed interpolation allowance independently of the authors' code. No supplied generator or verifier was executed.

Every one of the 8,329 used vertex rows passes its stored lower floor. All 21 fixed-row boxes are checked at all eight corners. Every one of the 5,247 comparison boxes passes its stored lower floor, with the following stronger independently obtained minimum margins:

| Model | Vertex rows | Interpolated boxes | Fixed boxes | Minimum certified margin, displayed numerically |
|---|---:|---:|---:|---:|
| Order 2 |1,853|1,213|0|0.0006883599374885603|
| Orders 3–5 |2,823|1,859|0|0.0004233897846772778|
| Order ≥6 |3,653|2,154|21|0.0000056016896502928435|

The remaining 559 boxes are energy or known-test prunes. Their exact verification and the exact geometry/coverage check of all 5,806 Table D boxes are recorded separately in `../arithmetic_gaps/verify_sd_geometry_prunes.py` and its result JSON.

### Exact arithmetic in the angular integration helper

`directed_quadrature.py` and `directed_quadrature.cpp` implement a reusable directed angular bound. Root coordinates are obtained from exact rational Machin and Taylor enclosures. Coefficient rounding error, root error and sample-coordinate rounding error are explicitly added. The sample norm correction and all final acceptance decisions use integer or rational arithmetic. A floating square root supplies only an initial guess to an integer square root; exact integer square comparisons correct and certify that root. Explicit bounds prevent integer overflow. The curvature term uses the printed 44/7 bound for 2π and minimizes the fourth-moment coefficient sum over integer component shifts.

### The interpolation grouping

Our first conservative implementation summed Euclidean error norms separately for each parameter coordinate. That unnecessarily large allowance failed to reproduce a small number of boxes. The final implementation first sums coordinate error bounds for each complex coefficient, and then takes the Euclidean norm of the resulting vector of coefficient bounds. This is a valid, sharper estimate and independently passed a second-agent mathematical audit.

In detail, let L_a,L_b,L_t be linear interpolation in the three coordinates. The identity

```
f − L_a L_b L_t f
 = (I−L_a)f + L_a(I−L_b)f + L_a L_b(I−L_t)f
```

and positivity of the interpolation weights bound each coefficient's modulus error by the sum of its three coordinate errors. Parseval and the norm's Euclidean Lipschitz bound then give the square root of the sum of the squares of these total coefficient bounds. There is no missing mixed derivative term. Raw-row magnitudes and edge differences are bounded by their vertex/edge maxima because the raw tensor interpolation is affine in each coordinate.

## Numerical minimizer: useful cross-check, not a certificate

`numerical_minimizer.py` independently solves the three stationary/equal-height equations at 60-digit precision with the series truncated at n=18. Its displayed values are:

```
q ≈ 0.2802544924273891969913432770648196802
t ≈ 0.4346017546999657350889005265842735678
y ≈ 0.6380400142128356294032142981903519411
A ≈ 1.709171425067672191211069419289587661
1/A ≈ 0.5850788196745135931824038724393763529
```

These extended digits are numerical only. The certified A interval gives the exact reciprocal enclosure

\[
\frac{100000000}{170917143}<\frac1{A_*}<\frac{50000000}{85458571}.
\]

For example, the wider decimal enclosure 0.58507881798 < 1/A_* < 0.58507882142 is rigorous. The certificate does not certify all the displayed numerical digits.

## Reproduction

From this directory, with the source archive's JSON files at `../source/anc/`:

```bash
python verify_section3.py
python verify_section4_covers.py
python verify_section4_derivatives.py
python verify_d_rows.py
```

The first three checks use Python's standard library. The Table D checker additionally uses NumPy and a C++17 compiler; its integer kernel compiles automatically. The optional numerical cross-check uses mpmath. Result JSON files preserve exact rational or integer endpoints as well as readable decimal displays. Table D's full row replay took roughly 35 seconds in this environment.
