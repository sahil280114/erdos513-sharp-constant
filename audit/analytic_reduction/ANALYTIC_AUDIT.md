# Erdős 513 manuscript: analytic reduction and strict-peak audit

## Scope and conclusion

This audit covers the universal reduction in Section 5, the plateau theorem in Section 6, both parts of Lemma 7.1, the Fourier test and norm infrastructure in Section 8, and the classification and angular certificates for strict peaks in Section 9 of Howe–Huffman–Kohlmeyer–Kruer, *The sharp constant in the Erdős maximum-term problem*, Hexagon 2611.00583v1.

**Result:** the checked analytic reductions and numerical proof obligations pass. Section 9.2 contains one definite residue-classification error. A complete local repair uses the paper's existing sparse-residue estimate and its existing all-pairs certificate. No new numerical table is required. The manuscript should not be described as error-free.

This is not, by itself, a verdict on the whole theorem. Sections 2–4 and 10–12 and the remaining certificates have separate audits. In particular, passing these tests alone does not establish the sharp global constant.

The source audited is `source/main.tex`, SHA-256 `65f69f0830ba826306858504f0871579be3af2a21347020a9ba3ca438e6e358b`. PDF text extraction drops some conjugation bars and square-root symbols; every suspect displayed identity was checked in the TeX before being classified as an error.

## A concrete local error and its repair

### The incorrect assertion

Section 9.2 classifies short relations among three distinct residue characters `0, u0, v0`. It says that, up to the stated symmetries, the same-sign pairs `(1,1)` and `(1,2)` give an arithmetic progression.

The `(1,2)` assertion is false. For example, modulo 13, take

\[
\{0,u_0,v_0\}=\{0,1,6\}.
\]

Then `u0 + 2*v0 = 0 (mod 13)`, both nonzero characters have order 13, and their difference has order 13. Thus this is in the part of the classification under discussion. No point is an arithmetic-progression midpoint:

- `2*0 != 1+6 (mod 13)`;
- `2*1 != 0+6 (mod 13)`;
- `2*6 != 0+1 (mod 13)`.

For the actual strict-peak notation this pattern can arise from gaps `(d,E,D)=(12,13,6)`, since the nonzero residues relative to the middle shared index are `-12=1` and `6` modulo 13. This example refutes the combinatorial classification assertion; it is not a counterexample to the norm-cap theorem.

### Complete correction

If `u0 + 2*v0 = 0`, the residues are `{0,-2*v0,v0}`. Apply the affine map

\[
r\longmapsto v_0-r.
\]

The set becomes `{0,v0,3*v0}`. This is the sparse pattern already handled in Section 8.1, not the arithmetic-progression pattern.

The step `v0` has order at least the larger of the orders of `u0` and `v0`, because `u0=-2*v0`. In the relevant classification branch at least one of those orders is at least ten, so the sparse estimate's order-at-least-ten hypothesis holds.

Translation of the characters multiplies the scalar test by a unit character and changes no absolute value; reflection conjugates the characters and can be absorbed by conjugating the arbitrary coefficient phases. Consequently the sparse all-pairs majorant applies. It is symmetric in the three component magnitudes. The all-pairs strict-peak model uses unit radial ceilings and covers all `a,b` in `[0,1]^2`, so both radial parameters remain in its existing domain.

**Required textual correction:** classify `(1,1)` as arithmetic-progression type and `(1,2)` as sparse `{0,j,3j}` type, alongside the other sparse cases. Route the latter case to the all-pairs model. All other cases and all table sizes remain unchanged.

The existing all-pairs certificate was independently replayed exactly: all 48 comparison boxes are positive, with certified minimum margin greater than `0.00177642368467654`; its six energy boxes and 27 reflection boxes were also checked separately. Thus the repair has a checked numerical endpoint.

A numerical optimization also tested the arithmetic-progression surrogate itself on this residue set with arbitrary normalized coefficient magnitudes and phases. It did not find a violation of that surrogate. This does not prove the surrogate valid in this case, and the repair above does not rely on that experiment.

## Section 5: universal reduction

The following steps were checked algebraically.

1. Absolute convergence gives local finiteness of the upper envelope of the affine logarithmic coefficient magnitudes. Unbounded support forces exposed indices and transition radii to tend to infinity.
2. The eventual norm cap is less than the square root of three, so Parseval excludes three simultaneous maximum terms at a late transition.
3. Finite Taylor truncation retains the selected exposed terms and approximates the finitely many selected circle norms with arbitrary accuracy. Retaining the largest selected exposed index also retains the envelope over the selected finite interval. The strict cap gives the required slack. Polynomial reversal therefore legitimately imports the local comparisons in the opposite order.
4. Exclusion of a strict local maximum and of an equal pair followed by a decrease makes every sufficiently late decrease propagate backwards as a chain of strict decreases. Its length is bounded by a fixed positive integer gap at the beginning of the range. Hence the gaps are eventually nondecreasing. The reflected equal-pair exclusion then makes them eventually constant or eventually strictly increasing.
5. In the increasing case, the reversed plateau bound applies to `d_k * Delta_k`. Divergence of the sum of plateau lengths implies divergence of the reciprocal-gap sum. If there were no arbitrarily late fixed-length blocks of nearly equal successive gaps, blockwise geometric growth would contradict that divergence.
6. On a block whose successive ratios are at most `1.0001`, the four exterior residues are distinct except when `P+R=2D`. In that exception, `D/gcd(D,P) >= D/(D-P) > 10000`.
7. With the paper's normalization the coefficient identity is

\[
h_{k+1}(j)=\overline{A_k}\,e^{j\Delta_k}h_k(j+d_k).
\]

The TeX contains the conjugate correctly. Both displayed real-pairing cancellations follow. The known terms give `N_k=2+(x_k^2+y_k^2)/3`; only four boundary terms survive, each at most one third in absolute value.
8. The exact final arithmetic is `2*224*(1-C0/(12/7)) = 800576/600000 > 4/3`.

These steps are valid assuming the separately checked/local theorems they invoke; the sharp arithmetic theorem of Section 12 remains a separate dependency.

## Section 6: plateau theorem

The projection to two residue components, independent phase gauges, coefficientwise real-part symmetrization, and deletion of the low-degree tails preserve the required anchors and give the stated norm increase at most `2q/(1-q)`. The coefficient at index `N+E-d` is correctly retained.

The two vector rows and their positive radial transport factors were checked. The first scalar component's two Schur transformations give exactly the stated disk constraint on `c` and the Schwarz–Pick constraint on `u`. The weighted evaluation at `(3+4i)/5` with multiplier `(24-7i)/25` gives weights `24/25, 4/5, 0, -4/5`; the Parseval and tail estimates therefore have the stated signs and constants.

### Table P

Independent exact rational arithmetic checks all 41 rectangles. Their interiors are disjoint, they lie in the initial rectangle, and their total exact area is two. Rejection counts in the four listed tests, taking the first applicable test, are `2,11,13,15`. Every rectangle is rejected.

### Matrix subdivision

The compressed multiplication operator has the stated three columns. The Gram entries, principal-minor signs and determinant formula were checked from those columns. An independent C++ implementation uses outward fixed-point interval operations at scale `2^24`, with 128-bit intermediate integer products.

All ten slab counts and maximum depths match the manuscript exactly. In total the replay visits **1,147,740 boxes** and rejects every leaf. No author-supplied executable code was used.

Files:

- `check_plateau_matrices.cpp`
- `plateau_matrix_results.json`
- `check_small_certificates.py`
- `small_certificate_results.json`

## Lemma 7.1: increasing-gap tests

The separated-character case uses exact cyclic orthogonality followed by the square-root mean bound. The rational half-angle transformation, the derivative bounds and the midpoint-rule error allowance were checked.

The independent 256-cell, 4096-node rational replay gives minimum lower margin

\[
0.00514805165003709\ldots,
\]

which exceeds the manuscript's `0.0051476`.

For the progression case, the two-circle test formula follows from `P+R=2D`. The parameter domain is covered by exactly 192 cubes with 333 vertices. Root coordinates were enclosed using exact Machin and alternating Taylor bounds, then all sampled modulus upper bounds used integer square roots. The 128-by-64 vertex grids give minimum lower margin

\[
0.0133108587582960\ldots,
\]

at the vertex `(x, Re gamma, Im gamma)=(2,-2,0)/5`, exceeding the claimed `0.0133108`. After the parameter interpolation allowance of `1/100` and the polygon error at order 2048, a positive margin greater than `0.00163675161543887` remains.

Both conclusions are exact directed arithmetic checks, not floating numerical evidence.

## Section 8: norms, transport and attenuation

### Norm majorants

The moment identities and the Jensen tangent identity were checked. The character-order thresholds remove the indicated aliases: order at least six for the two-component degree-five estimate, at least seven for the progression cubic moments, and at least ten for the sparse `{0,j,3j}` cubic moments.

For the graph correction with every weight used in the paper, `eta <= 1/4`. On the unit sphere, the tangential Hessian bound `D^2 P <= 4` yields convexity of the homogeneous norm. Its magnitude partial derivatives are nonnegative.

For the progression correction, write `P=y^2*z^2/4+x^2*(y-z)^2/16`. On the nonnegative unit sphere the Hessian upper bound is `15/16`: the two elementary quartic estimates give `3/4*(y^2+z^2)+3/8*(x^2+(y-z)^2/2)`, and `(y-z)^2 <= y^2+z^2` completes the bound. The magnitude derivatives are nonnegative. Convexity on magnitudes plus coordinatewise monotonicity gives the complex-coordinate triangle inequality.

For the additional two-component correction, the displayed integral representation has positive density and the Fourier coefficients reproduce the formula exactly. It therefore supplies convexity and coordinatewise monotonicity. All used norms are bounded by the Euclidean norm, so their Lipschitz constant with respect to it is at most one.

### Why artificial radial ceilings are valid

One should interpret attenuation as a transformation of the dual test. Attenuating selected function components does not in general preserve a scalar supremum norm, and that stronger assertion is not needed.

At knot k let `A_k` be the diagonal contraction on selected components, and let `P_k` be a test constructed for the attenuated artificial model. Its pairing with the transformed profile equals the original profile's pairing with `A_k P_k`. The original scalar cap bounds this by the actual cyclic mean of that test, and

\[
\text{cyclic mean}(A_kP_k)
\le \Psi(A_kP_k)
\le \Psi(P_k).
\]

The second inequality follows from the verified coordinatewise monotonicity. Thus inequality (8.2) remains valid. The H and G factors in Section 9.2 lie between zero and one at all three knot times, preserve their respective endpoint anchors, and shift their transport frequencies by exactly the required amounts.

### Integration and interpolation

Equation (8.4) follows from linear interpolation, the Green-kernel remainder and discrete orthogonality. The frequency-span condition is sufficient even after the independent component frequency shifts. The pure-coordinate interpolation bounds, the fractional-power derivative bounds, the logarithm series upper bound, and the product rule for interpolated raw rows were checked. Only nonnegative transport exponents occur in the applications; negative powers appear in derivative bounds on boxes bounded away from zero, or have zero prefactors in the integer-exponent cases.

## Section 9: complete strict-peak angular replay

The initial floating screen was followed by a directed replay of **every angular comparison box**. The directed code uses:

- exact integer comparisons to bracket rational endpoint powers at scale `2^48`;
- outward intervals for transported complex coefficients and the numerator;
- exact rational derivative bounds and positive rounding for the interpolation allowances;
- the independent integer quadrature helper in `certificates/directed_quadrature.py` and its C++ kernel;
- exact Machin/Taylor root enclosures, integer sample energies, integer square roots, and the proved angular interpolation error.

Floating point is used only to seed an integer-power bracket. Exact comparisons adjust and verify that bracket; no acceptance decision depends on floating point.

| Model | Comparison boxes | Certified minimum lower margin |
|---|---:|---:|
| Euclidean | 97 | `0.0000491773518482060` |
| AP, midpoint F | 83 | `0.000000740865043325724` |
| AP, midpoint H | 77 | `0.000207095149654692` |
| All pairs | 48 | `0.00177642368467654` |
| Two edges at F | 48 | `0.00448553490083391` |
| Two edges at G | 79 | `0.000971845366471235` |
| Coincident order 2 | 329 | `0.000516034948089926` |
| Coincident order 3 | 312 | `0.00146197446485050` |
| Coincident order at least 4 | 1216 | `0.000327494007685578` |

The table displays decimal approximations of the exact positive rational bounds stored in the result files. There are **2,289 comparison boxes** in total.

Our own coefficient and derivative bounds differ slightly from the authors' implementation. In 26 variable-ratio boxes the replay proves a smaller positive margin than that box's published floor. Every one still has a strictly positive independently certified bound, sufficient for the contradiction. This does not refute a published floor: the independently computed quantity is a conservative lower bound, not an upper bound on the actual margin. We do not claim to have reproduced those 26 floors.

All nine exact closed-box covers were checked for containment, positive widths, pairwise disjoint interiors and exact total volume. The separate number-theory agent's `arithmetic_gaps/verify_sd_geometry_prunes.py` also independently checked these covers and every non-row exclusion, including the 196 variable-ratio energy boxes, 180 radial boxes, 32 ordinary two-point boxes, four weighted two-point boxes, and the three-stage bootstrap proving `u>1/46`. Those are separate from the angular comparisons, and their result is in `arithmetic_gaps/sd_geometry_prunes_result.json`.

Files for the angular comparisons:

- `check_s_peaks.py`: floating diagnostic and exact geometry.
- `check_s_peaks_exact.py`: directed comparison replay.
- `s_peaks_exact_results.json`: exact rational bounds for all nine models.
- `s_exact_*.json`: individual model checkpoints.

With the explicit `(1,2)` residue reclassification above, the checked cases cover the strict-peak alternatives used by Section 5.
