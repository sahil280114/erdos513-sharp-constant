# Independent audit of the arithmetic-gap argument for Erdős 513

**Manuscript:** Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer, *The sharp constant in the Erdős maximum-term problem*, Hexagon 2611.00583v1, manuscript dated 17 November 2026.

**Audit date:** 24 November 2026.

**Source inspected:** `../source/main.tex`, with its supplied ancillary JSON tables. The parent audit identifies the source archive by SHA-256 `65f69f0830ba826306858504f0871579be3af2a21347020a9ba3ca438e6e358b`.

## Finding and limits

I found **no fatal gap or counterexample** in the parts independently checked here. A later cross-check by the algebra auditor found a **false residue-classification statement in Section 9**: the same-sign relation \(u_0+2v_0=0\) belongs to the sparse case, not the arithmetic-progression case. I independently verified the local repair described in Section 6 below; it uses the existing all-pair inequality and an already supplied Table S model, without new numerical data. The manuscript text should be corrected before describing the argument as fully validated.

All 6,752 arithmetic-window leaves in Table A passed a new exact rational interval implementation, including their geometry and sector orientations. The Fourier quadratic forms in Section 12 agree with an independent derivation and with direct finite-cycle differentiation. The limiting, phase-synchronization and periodic-closing arguments appear valid under the preceding reductions.

This is a scoped proof audit, not a claim of a complete formal verification of the manuscript. In particular, this report does not independently certify the angular row comparisons in Tables S and D, the earlier theta-family minimization, or the entire Section 8 norm theory. Other audit work is checking those obligations. Exact S/D cover geometry and all non-row prunes were checked here separately.

## 1. Table A: complete exact arithmetic replay

`verify_a_exact.py` reconstructs each angular moment directly from the stored integer weights and the rational circle parametrization

\[
\chi(t)=\frac{1-t^2+2it}{1+t^2}.
\]

The raw moments are exact Gaussian rationals. Each real and imaginary coordinate is then enclosed on the grid \(2^{-96}\); subsequent interval operations use Python `Fraction`. This adds a small rigorously propagated enclosure to the manuscript's exact-moment rule. Square roots are rounded upward at scale \(2^{56}\). Floating point is used only to display the resulting exact positive margins.

The reconstruction accounts for the distinct coefficient normalizations in A1, A2–A4, A5–A8 and A9–A11; ordinary versus corrected virtual-circle groups; annular versus disk supports; the special \(.0075\) correction in A5; each tail allowance; and the radial-floor slope correction in A7, A9 and A10. It checks \(m^{k-1}\ge R^k\) at each corrected depth where this stronger rule is used.

Phase interval endpoints are exact rational powers of \(\chi(t)\). Cardinal points are included using exact oriented cross products. Sector widths are certified by successive powers of the endpoint quotient, whose base argument lies in \((0,\pi/2)\). This prevents an accidental reversal or wraparound of a product sector. The support of the adverse direction is evaluated at all four corners of each complex factor rectangle.

All target-root rectangles and all leaf partitions pass exact containment, disjoint-interior and volume checks; phase-only partitions pass exact endpoint adjacency checks.

| Cover | Leaves | Smallest certified positive margin, decimal display |
|---|---:|---:|
| A1 | 69 | \(2.9086399750860744\times10^{-4}\) |
| A2 | 1,564 | \(1.0986358357838149\times10^{-7}\) |
| A3 | 394 | \(6.653831159380700\times10^{-6}\) |
| A4 | 171 | \(1.788860772775763\times10^{-6}\) |
| A5 | 593 | \(1.556652609156603\times10^{-6}\) |
| A6 | 43 | \(2.241708013273890\times10^{-5}\) |
| A7 | 54 | \(1.759987572389528\times10^{-5}\) |
| A8 | 1,746 | \(1.137064513603048\times10^{-5}\) |
| A9 | 975 | \(1.571370569333755\times10^{-6}\) |
| A10 | 654 | \(6.232564527724678\times10^{-7}\) |
| A11 | 489 | \(1.877248010300320\times10^{-7}\) |
| **Total** | **6,752** | **All strictly positive** |

The exact margins, worst leaf in each part and machine-readable scope are in `a_exact_result.json`. The preliminary `verify_a_float.py` and `a_float_result.json` remain as diagnostic provenance, not as the certificate.

## 2. Bilateral limits and virtual circles

The curvature-product identity was checked directly from gauging adjacent tied coefficients to one. At the knot between indices \(j,j+1\),

\[
b_j(-n)=\prod_{r=0}^{n-1}w_{j-r}^{n-r},\qquad
b_j(n+1)=\prod_{r=0}^{n-1}w_{j+1+r}^{n-r}.
\]

It is polynomial in the curvatures, so it also survives a limit in which a curvature vanishes. Parseval gives a uniform curvature bound below one; the resulting Gaussian tails justify passing from finite coefficient windows to full bilateral profiles with the same cap. Taking limits after translations allows the supremum of the curvature moduli to be attained when the A2 or A11 argument needs it.

For the reflected average, the virtual-radius exponent is

\[
T_k+T_{n-1}-kn=\frac{(n-k)(n-k-1)}2\ge0.
\]

Thus every scaled maximum-term candidate is at most one. The maximum-modulus argument on the annuli between actual knots extends the cap to the virtual radii; a vanishing curvature gives a terminating outward side and a disk version of the same argument. Under \(m^{k-1}\ge R^k\), adjacent-term ratios place the maximum at displacement \(k\), allowing a tie at \(k+1\). The linear sector functional

\[
J_{l,r}(z)=\frac{\Re((\bar l+\bar r)z)}{1+\Re(\bar l r)}
\]

majorizes \(|z|\) on the indicated sector because it equals \(s+t\) on \(z=sl+tr\), \(s,t\ge0\). This validates the corrected groups used in the replay.

## 3. Phase synchronization

The proof does not require an independently chosen conjugation for each curvature. A3 first confines all phases to a union of two conjugate sectors. The half-angle evaluations at \(\pm\pi/6\) then exclude adjacent curvatures with opposite weak imaginary signs, including a zero imaginary part. Their strict signs therefore agree across the whole bilateral sequence, so a single global conjugation puts every curvature in the positive sector.

I independently rederived the even/odd estimate. With the paper's notation, its adverse bracket is

\[
(3R/c-1)(s_1^2+s_2^2)-2s_1s_2
+2h(s_1+s_2)+6e.
\]

The signs and the cross term are correct, and separate convexity reduces its maximum on the rectangle to the four corners. The parent audit additionally checked those four numerical corner inequalities exactly.

## 4. Section 12: Fourier symbols and error terms

I independently expanded the products to second order before comparing with the manuscript. The first-variation shifts \(r\) and \(-1-r\) give the scalar multiplier

\[
e^{-i\omega/2}\left[\cos(\omega/2)U_\omega
-\sin(\omega/2)V_\omega\right].
\]

Reflection in the angular variable cancels the mixed \(U,V\) term. Pairing opposite Fourier frequencies makes the remaining scalar weights even, canceling the cross terms between the real and imaginary deviation series. The resulting energy is exactly

\[
\frac{1+X}{2}|U_\omega|^2+
\frac{1-X}{2}|V_\omega|^2.
\]

In the mean quadratic product, repeated occurrences of one shift contribute \(\binom{n-r}{2}\); different shifts contribute \((n-r)(n-s)\cos((s-r)\omega)\). Consequently the paper's \(K_n^\sharp\) and the factor \(4\bar H_*\) in \(Z_\omega\) are correct. The associated matrix is

\[
\begin{pmatrix}\Re Z_\omega&-\Im Z_\omega\\
-\Im Z_\omega&-\Re Z_\omega\end{pmatrix}.
\]

For a complex coefficient, the real row is \(T(z)=(\Re z,-\Im z)\). Combining the two Fourier frequencies in the real linear variation gives the row

\[
e^{-i\omega/2}\left[
\cos(\omega/2)T(2\bar H_*U_\omega)
+i\sin(\omega/2)T(2i\bar H_*V_\omega)\right].
\]

Differentiating the entire row, including \(\bar H_*\), gives the stated derivative matrix. The zero and self-opposite frequencies are covered by continuous endpoint values; they require no missing extra factor. Period-one constant deviations give the ordinary second derivative of the theta profile, and period-two alternating deviations give the expected sine-only first-variation symbol.

The product remainder bounds also have the stated constants. In particular,
\(\|v_i v_j\|_2\le e_*\Delta\) and
\(\langle|v_i v_jv_l|\rangle\le e_*\Delta^2\)
hold even when shifts coincide, by the uniform bound and Cauchy–Schwarz. The bounds on the nonlinear value and derivative errors follow from these estimates and the first-variation bounds. Completing the square gives exactly the retention losses \(h/(1-h)\), \(p_i/(1-p_i)\) and \(q_i/(1-q_i)\).

I compared the parent's `../verify_section12.py` with these formulas and the TeX. Its powers, polynomial indices, conjugations, factors, derivative rows, retention weights, tail additions and interval square-root arithmetic match. Its recursive box procedure covers the complete parameter rectangle. A different leaf count from the manuscript can result from tighter valid interval evaluations and is not itself a coverage defect.

As a separate diagnostic, `check_fourier_identities.py` differentiates the finite products directly and compares the result with trigonometric Fourier sums, avoiding the manuscript's polynomial quotient implementation. All **108 tests** passed, using periods 1, 2, 3, 4, 5, 6, 7, 8 and 13, constant and alternating deviations, and deterministic random complex deviations. Maximum absolute discrepancy was \(8.53\times10^{-14}\); maximum relative discrepancy was \(9.83\times10^{-16}\). This is a floating-point identity check, not an additional exact certificate. Results are in `fourier_identity_result.json`.

## 5. Periodic closing

The strict cap is essential and is present. Uniform Gaussian tails first reduce every profile to a fixed finite curvature window with controlled error. A finite net can be chosen inside the intersection of the two closed curvature disks, so quantization preserves the required closed constraints. Uniform continuity controls the change in the truncated profiles.

The sequence of quantized windows is an infinite walk in a finite directed graph. A directed cycle gives a periodic sequence, and the prefix/suffix overlap rule ensures every repeated finite window occurs in the quantized sequence. The same truncated-profile bound and uniform tail retain a strict cap below \(A_*\). This contradicts the periodic quadratic comparison. I found no boundary, compatibility, or zero-period defect in this step.

## 6. Sections 9–10: structural and non-row checks

The strict-peak residue split is exhaustive: the two exterior residues coincide precisely when \(d+D=E\). The distinct-case short-relation classification requires the following correction, identified by the algebra auditor and then independently checked here.

The manuscript assigns both same-sign pairs \((1,1)\) and \((1,2)\) to an arithmetic progression. The second assignment is false. For example, \(\{0,1,6\}\) modulo 13 satisfies \(1+2\cdot6=0\), but is not a three-term arithmetic progression. If \(u_0+2v_0=0\), the affine change of character frequencies

\[
r\longmapsto v_0-r
\]

sends \(\{0,u_0,v_0\}\) to \(\{v_0,3v_0,0\}\). This is the sparse configuration \(\{0,j,3j\}\) with \(j=v_0\). Moreover \(\operatorname{ord}(u_0)=\operatorname{ord}(-2v_0)\le\operatorname{ord}(v_0)\), so the step has order at least ten in the branch under consideration. The swapped relation \(2u_0+v_0=0\) has the same repair with the roles exchanged.

At each fixed angular fiber, translating character frequencies multiplies the scalar test by a unit character; negating frequencies permutes the cyclic samples. The all-pair norm is symmetric in the three component magnitudes. Therefore Section 8's sparse-case all-pair estimate applies with the same coefficient components, after a harmless permutation of their angular labels. No reversal or reordering of radial transport is required. The existing **All-pairs** model with \((h,r,s_1)=(1,1,1)\), its unit ceilings and its Table S cover apply unchanged. This is a local textual repair, not a new analytical or computational lemma.

With this correction, the short-relation list accounts for the progression, sparse, two-edge and relation-free alternatives. In particular, the other relation \(2u_0=3v_0\) gives the stated step \(j=u_0-v_0\), with \(u_0=3j,v_0=2j\). The conditioning argument with an order-two or order-three character leaves order at least four when the other order is at least ten.

The artificial-ceiling attenuation argument depends on the componentwise contraction properties of the Section 8 surrogate norms. I flagged that dependence to the parent audit; this report does not replace the separate Section 8 check.

The weighted-Gram argument's residue separation, row-sum bound, removal of the known coefficient, and the onset of the far-tail contributions are consistent with the stated reduced-order hypotheses. The half-angle geometric sum defining \(S(Y,c)\) was checked. The three-step weighted radial bootstrap was recomputed exactly with upward square roots and reproduces the stated positive margin floors.

`verify_sd_geometry_prunes.py` independently checks all **3,023 S boxes** and **5,806 D boxes** for exact geometry. It checks row identifiers, dimensions, vertex ordering, vertex-point references, positivity of the supplied floors, and recomputes **every non-row prune**. Fractional-power prune bounds use exact integer comparisons; cosine bounds use rational Machin-formula enclosures for \(\pi\) and a directed Taylor bound. All passed. Its result file explicitly records that angular row comparisons are not replayed by this script.

## 7. Independent resolution of the Table D interpolation grouping

The D auditor's initial implementation summed a separate Euclidean error norm for each parameter coordinate. That is valid but unnecessarily conservative and did not reproduce all box floors. The corrected implementation sums coordinate-error bounds for each complex coefficient first and then takes one Euclidean norm per knot. I independently checked the mathematical validity of that change and the relevant implementation in `../certificates/verify_d_rows.py`.

Let \(L_a,L_b,L_t\) be endpoint interpolation in the three coordinates and \(L=L_aL_bL_t\). For a scalar or complex coefficient function \(f\),

\[
f-Lf=(I-L_a)f+L_a(I-L_b)f+L_aL_b(I-L_t)f.
\]

Each \(L_i\) is a convex average, so it preserves any uniform bound on a complex modulus. If the one-coordinate interpolation errors are bounded by \(\delta_{a,c},\delta_{b,c},\delta_{t,c}\), the full error in coefficient \(c\) is bounded by their sum. Parseval and Cauchy–Schwarz then give

\[
\left\langle\|P_k-LP_k\|_2\right\rangle
\le
\left(\sum_c\left(\sum_i\delta_{i,k,c}\right)^2\right)^{1/2}.
\]

This is precisely the new coefficientwise grouping. It is at most the old sum of coordinatewise norms by the Euclidean triangle inequality, while remaining a rigorous error bound.

For a raw tensor-interpolated entry \(r\) and transport factor \(g\), the pure second derivative in one coordinate is

\[
(rg)''=r g''+2r'g',
\]

because the raw entry is affine in that coordinate. Its magnitude is bounded by \(M B_2+2D B_1/w\): \(M\) is the maximum raw vertex magnitude, and \(D\) is the maximum corresponding edge difference. Both bounds hold throughout the other coordinates because their interpolation weights are nonnegative and sum to one. The interval interpolation remainder therefore gives exactly

\[
\delta=\frac{w^2 M B_2}{8}+\frac{w D B_1}{4}.
\]

There is no missing mixed derivative; the tensor telescope only needs pure-coordinate errors. Contributions to a replaced pivot coefficient are first summed by the scalar triangle inequality. The numerator's errors are summed linearly. Convexity of the norm at the tensor interpolant then yields the final lower margin

\[
\min_v F_v-\delta_N-
C\sum_k\left(\sum_c\left(\sum_i\delta_{i,k,c}\right)^2\right)^{1/2}.
\]

The implementation correctly uses real raw entries for the phase-independent known-anchor numerator, complex magnitudes for polynomial coefficients, and phase-factor derivatives only on the phase-bearing known coefficient. The D auditor reports that the corrected exact replay passes all 8,329 vertex floors and all 5,247 comparison-box floors. Those numerical results belong to the separate D result file; this section independently validates the grouping that resolves the discrepancy.

## Reproduction

Run from an environment with Python and NumPy:

```sh
python arithmetic_gaps/verify_a_exact.py
python arithmetic_gaps/verify_sd_geometry_prunes.py
python arithmetic_gaps/check_fourier_identities.py
```

These scripts read the supplied source tables relative to their own paths. The exact checks require only Python's standard library; NumPy is used only for the floating Fourier diagnostic.
