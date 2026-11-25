# Erdős 513: independent validation and a local correction

**Audit date:** 24 November 2026.  
**Verdict:** The claimed theorem is supported by this audit **after one explicit correction to Section 9.2**. The original version contains a false residue-classification assertion. Its repair uses a case and numerical certificate already present in the manuscript. Every required finite comparison was independently checked with exact rational or directed integer arithmetic, and no further proof-breaking defect was found in the analytical review.

This is a mathematical and software audit by ChatGPT with parallel agents. It is not a Lean formalization, an announcement of journal acceptance, or a determination of prize eligibility. The theorem and the original proof remain the work of the manuscript's contributors. The correction and validation programs in this package are audit work.

## 1. Precisely what was audited

Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer, **The sharp constant in the Erdős maximum-term problem**, Hexagon **2611.00583v1**, dated 17 November and posted 18 November 2026, 27 pages.

- Record: <https://hexagonmath.org/2611.00583v1>
- PDF: <https://hexagonmath.org/pdf/2611.00583v1>
- Source: <https://hexagonmath.org/src/2611.00583v1>
- Source browser: <https://hexagonmath.org/src/2611.00583v1/files>
- Problem: <https://www.erdosproblems.com/513>

This is a **Hexagon identifier**. It should not be confused with an unrelated arXiv item with the same digits. The record identifies version 1 as current and licenses its contents under CC BY 4.0. The original PDF, TeX and ancillary tables are retained unchanged here with that attribution. `section9_correction.patch` is a proposed correction stored separately; it has not been applied to the retained source or sent to the contributors.

The SHA-256 of the audited `source/main.tex` is:

`65f69f0830ba826306858504f0871579be3af2a21347020a9ba3ca438e6e358b`

The original source-table hashes and byte counts are in `source_manifest.json`. All matched. Author-supplied verification code was not executed: the audit reconstructed the comparisons from the formulas and raw numerical data.

## 2. The mathematical result

For a transcendental entire function

\[
f(z)=\sum_{n\ge0}a_nz^n,
\qquad
\mu(r,f)=\max_n|a_n|r^n,
\qquad
M(r,f)=\max_{|z|=r}|f(z)|,
\]

the manuscript determines

\[
B=\sup_f\liminf_{r\to\infty}\frac{\mu(r,f)}{M(r,f)}.
\]

Its answer is the reciprocal of the minimum circle norm in the two-parameter He–Tang theta family. It also characterizes the minimizer by three real equations and constructs an entire function attaining the optimum.

The audit reproduces the numerical solution

\[
q_*\approx0.280254492427389197,
\quad t_*\approx0.434601754699965735,
\quad y_*\approx0.638040014212835629,
\]

\[
A_*\approx1.709171425067672191,
\qquad B=1/A_*\approx0.585078819674513593.
\]

The long decimal strings are numerical cross-checks. The independently verified rigorous enclosure furnished by the proof is

\[
1.70917142<A_*<1.70917143,
\]

and consequently

\[
\frac{100000000}{170917143}<B<\frac{50000000}{85458571},
\]

which implies the outward decimal bounds

\[
0.58507881798<B<0.58507882142.
\]

The exact characterization, rather than a finite decimal expansion, specifies the claimed answer.

## 3. The actual error, and its complete repair

### False assertion in version 1

In Section 9.2, on printed page 15, the proof classifies a relation of the form

\[
u_0+2v_0=0\pmod E
\]

as giving an arithmetic progression of the three residues \(\{0,u_0,v_0\}\). This is false.

For a concrete witness, take \(E=13\), \(u_0=1\), \(v_0=6\). Then \(1+2\cdot6=0\pmod{13}\), but \(\{0,1,6\}\) is not an arithmetic progression: twice each possible middle element is respectively \(0,2,12\), whereas the sums of the other two elements are \(7,6,1\). Both nonzero residues have order 13, as does their difference, so this witness lies in the branch under discussion. It can correspond to peak gaps \((d,E,D)=(12,13,6)\), whose exterior residues are \(-d=1\) and \(D=6\) modulo 13.

This finding invalidates that classification sentence. It is not a counterexample to the claimed extremal theorem.

### Correct classification

Since \(u_0=-2v_0\), apply the affine reflection \(r\mapsto v_0-r\):

\[
\{0,u_0,v_0\}\longmapsto\{v_0,3v_0,0\}.
\]

Thus this case is a translate/reflection of the already treated sparse configuration \(\{0,j,3j\}\), with \(j=v_0\).

In the relevant branch at least one exterior residue has order at least ten. Because

\[
\operatorname{ord}(u_0)=\operatorname{ord}(-2v_0)
\le\operatorname{ord}(v_0),
\]

the sparse step \(j\) has order at least ten. The sparse cyclic-mean estimate from Section 8 therefore applies. It gives the symmetric all-pair norm already used in the **All-pairs** model of Table S.

Frequency translation and reflection preserve the cyclic angular mean, and the all-pair norm is invariant under permutation of its components. There is no need to change the original radial transport or to rearrange its anchors. The existing unit ceilings \((h,r,s_1)=(1,1,1)\) and the existing Table S domain apply unchanged. The swapped relation \(2u_0+v_0=0\) is handled identically.

The All-pairs model has 81 boxes: 48 directed angular comparisons and 33 energy/reflection prunes. All passed. The independently certified minimum angular margin was greater than \(0.0017764236\). The correction therefore needs **no new numerical certificate or unproved estimate**.

`section9_correction.patch` supplies the corresponding replacement in the TeX. The detailed analysis is also in `analytic_reduction/ANALYTIC_AUDIT.md` and `arithmetic_gaps/ARITHMETIC_GAPS_LOGICAL_AUDIT.md`.

## 4. Completed exact checks

| Proof component | Independent result | Main output |
| --- | --- | --- |
| Section 3 rational theta example | All 216 Bernstein inequalities on 12 intervals passed; exact tail and final bound passed | `certificates/section3_result.json` |
| Section 4 global theta minimization | All three full covers passed; rejected/kept/depth counts were 149/2/15, 75/0/18 and 73/6/19 | `certificates/section4_cover_result.json` |
| Section 4 derivatives and uniqueness | All seven angular sign checks passed; restricted Hessian lower bound exceeded 18.89435 | `certificates/section4_derivative_result.json` |
| Table P preliminary plateau bound | All 41 rectangles passed exact coverage and rejection checks | `analytic_reduction/small_certificate_results.json` |
| Section 6 plateau matrix exclusions | All ten slabs completed; 1,147,740 boxes visited; all reported rejection counts and depths matched | `analytic_reduction/plateau_matrix_results.json` |
| Section 7 increasing-gap comparisons | All 256 separated cells and 333 progression vertices passed, with the interpolation and polygon errors deducted | `analytic_reduction/small_certificate_results.json` |
| Table S peak exclusions | Exact geometry for all 3,023 boxes; all 2,289 angular comparisons and all 734 other prunes passed | `analytic_reduction/s_peaks_exact_results.json`, `arithmetic_gaps/sd_geometry_prunes_result.json` |
| Table D equal-gap exclusions | All 5,806 boxes covered; all 8,329 used vertex floors and 5,247 comparison-box floors passed; remaining 559 prunes passed | `certificates/d_rows_result.json`, `arithmetic_gaps/sd_geometry_prunes_result.json` |
| Table A arithmetic windows | All 6,752 leaves passed exact interval, geometry, support and depth checks | `arithmetic_gaps/a_exact_result.json` |
| Table K adjacent-pair localization | All 1,107 leaves passed: 935 comparisons, 103 disk inclusions and 69 ordering exclusions | `k_replay_result.json` |
| Section 12 final spectral inequality | Full parameter/frequency interval cover passed, together with tails, scalar constants, weights and angular windows | `section12_result.json` |

The counts describe different objects: a visited subdivision node, a terminal box, a vertex row and a scalar Bernstein inequality are not interchangeable. They are not added together into a misleading total.

### Representative rigorous margins

- Table S smallest independent angular margin: greater than \(7.4086504\times10^{-7}\).
- Table D smallest independent interior comparison margin: greater than \(5.6016896\times10^{-6}\).
- Table A smallest independent margin: greater than \(1.0986358\times10^{-7}\), in A2.
- Table K four subtree margins: greater than \(2.2724306\times10^{-6}\), \(2.4638914\times10^{-6}\), \(1.5313815\times10^{-5}\), and \(9.3814680\times10^{-6}\).
- Section 7 progression margin after interpolation and the polygon correction: greater than \(0.00163675\).

These displayed decimals summarize exact positive rational lower bounds retained in the JSON files.

### Two differences in numerical reproduction

The spectral checker used a tighter valid interval evaluation and covered the full rectangle with **36** leaves, compared with the manuscript's 46. Its minimum lower endpoint among the two diagonal tests and determinant test was greater than 0.62066 after subtracting \((4/3)I\). Recursive subdivision establishes full coverage, so matching the original leaf count is unnecessary.

In 26 variable-ratio boxes of Table S, the independent conservative derivative estimates did not reproduce the authors' *individual stored margin floors*. Every one of those boxes nevertheless had a rigorously positive independent margin. The full Coincident-4 model had independent minimum margin greater than 0.00032749. Thus the inequalities required by the proof were verified, while those 26 particular reported floors were not independently reproduced. The JSON explicitly records this distinction.

## 5. Analytical transitions reviewed

The numerical comparisons alone do not prove the unrestricted theorem. The review also checked the following connections.

**Theta construction and limiting norm.** The bilateral scaling identity, the two equal maximum terms at the scaling radii, uniform control of the omitted negative terms, and the three-circles interpolation between successive radii give the stated entire-function construction.

**Arbitrary entire functions and exposed gaps.** Under a strict cap below the proposed optimum, Parseval excludes three-way ties. The finite-window reversal argument preserves the required maximum terms and strict cap. The local peak and flat-drop exclusions force the late gap sequence to be constant or strictly increasing. The plateau bound in reverse then forces divergence of the reciprocal-gap sum in the increasing case, yielding arbitrarily long blocks with adjacent ratios close to one.

**Increasing gaps.** The two-sided coefficient tests cancel at interior knots. The coefficient-transport identity contains the necessary conjugate \(\overline{A_k}\); an apparent missing bar in extracted PDF text was checked against the actual typesetting and TeX and was not an error. The four uncancelled boundary terms are controlled, and the 224-knot contradiction has the exact strict slack

\[
\frac{800576}{600000}-\frac43=0.00096>0.
\]

**Surrogate norms and artificial ceilings.** The relevant argument contracts the finite dual test componentwise and bounds its cyclic mean by the coordinatewise increasing surrogate norm. It does not require a claim that independently attenuating the unknown scalar profile preserves its supremum norm. Convexity, monotonicity and the Lipschitz estimates of the stated norms were checked.

**Bilateral limits and localization.** Joint diagonal limits preserve the polynomial curvature formulas, including zero-curvature cases. Uniform Gaussian tails and Fejér sums preserve the cap. Virtual radii inherit the appropriate normalized bound. The phase-synchronization argument rules out opposite adjacent imaginary signs before taking one common conjugation. The corrected virtual-circle and annular-sector support inequalities were included in the exact Table A replay.

**Final quadratic comparison.** The Fourier symbols were derived separately and checked for conjugation, signs, factors of two, repeated shifts, and zero/self-opposite frequencies. The reflected-angle cancellation, real variation rows and differentiated rows agree with the paper. The error estimates and retention constants leave a positive quadratic surplus of at least \((4/3-1)\Delta^2\).

**Periodic closing.** A strict norm gap permits uniform truncation and finite quantization of the bilateral sequence. An infinite walk in the finite graph of compatible windows contains a directed cycle. Repeating that cycle preserves the allowed windows; tail control retains the strict gap. The periodic comparison therefore rules out the bilateral counterexample as claimed.

A supplementary diagnostic compared direct finite-cycle differentiation with the Fourier matrices in 108 numerical tests, including periods one and two. Its largest relative discrepancy was about \(9.83\times10^{-16}\). This diagnostic is kept separate from the exact proof certificates.

## 6. Interpolation detail clarified during the audit

For Table D, summing Euclidean error norms separately for each coordinate was initially too conservative. A valid sharper method first sums the coordinate error bounds for **each coefficient**, and then takes the Euclidean coefficient norm at each knot.

If \(L_a,L_b,L_t\) are endpoint interpolation operators,

\[
f-L_aL_bL_tf=(I-L_a)f+L_a(I-L_b)f+L_aL_b(I-L_t)f.
\]

These operators are convex averages, so they preserve each uniform coefficient-error bound. If \(\delta_{i,k,c}\) bounds the error in coefficient \(c\) at knot \(k\) from coordinate \(i\), the total allowance is

\[
\delta_N+C\sum_k\sqrt{\sum_c\left(\sum_i\delta_{i,k,c}\right)^2}.
\]

For an interpolated raw entry \(r\) and transport factor \(g\), the identity \((rg)''=rg''+2r'g'\) gives the advertised \(w^2MB_2/8+wDB_1/4\) error. No mixed derivative is missing. With this justified grouping all published D vertex and comparison-box floors passed. The separate derivation is in the arithmetic-gap audit note.

## 7. How to reproduce

The checkers use Python 3, NumPy, and a C++17 compiler supporting `__int128` (GCC was used). The optional high-precision numerical minimizer uses mpmath. Exact acceptance decisions do not depend on ordinary floating-point rounding. In two fast routines, a floating value only supplies an initial guess for an integer root; integer comparisons establish and correct the final bracket. The global minimax checker uses numerical exploration to choose rational test points, followed by exact acceptance tests.

From this directory:

```bash
python -m pip install -r requirements.txt
python run_checks.py --list
python run_checks.py
```

Use `python run_checks.py --only section12` or another listed name to select an individual check. `--diagnostics` also runs the non-certifying numerical minimizer and finite-cycle diagnostic. The original data hashes are checked first. The C++ numerical kernel is rebuilt from included source; precompiled binaries are not distributed.

Outputs and execution logs are written inside the extracted directory. The source manifest and original source files are not altered. Running a checker regenerates its audit result JSON. The heavier routines can take several minutes, depending on the machine. The full suite was checked component by component during this audit; the convenience runner organizes those same commands.

The package contains the original PDF/source/tables, independent checkers, exact result records, the local correction, and detailed scoped audit notes. Generated binary caches, interpreter caches and duplicate copies of the source archive are omitted.

## 8. Scope of the verdict

The original version should be accompanied by the Section 9.2 correction. With that correction, all finite obligations were discharged in the independent programs and the analytical argument survived review. This is substantial evidence for a valid computer-assisted solution of Erdős 513, rather than merely a numerical improvement within the theta family.

The remaining trust is the ordinary trust of a computational proof audit: the translated mathematics, checker implementations, Python/C++ integer arithmetic, compiler and runtime. The entire argument has not been checked by a theorem-prover kernel. No external submission, author contact or status update was made as part of this task.
