# Erdős 513 / JSP-000411: corrected proof and complete Lean formalization

**Working status, 26 November 2026: the full target is proved in Lean**
(`Erdos513.sharpMaximumTermTheorem : Erdos513.Target.SharpMaximumTermTheorem`,
verified by `scripts/verify_project.py`). The manuscript and proof were submitted
for review in **[Justin Sun Prize PR #5641](https://github.com/TheJustinSunPrize/awards/pull/5641)**
on 26 November 2026. Submission is not organizer acceptance or an award.
See [`HANDOVER_NEXT_AGENT.md`](HANDOVER_NEXT_AGENT.md) for the proof map, the trust
base and how to reproduce the build. The [verification-record index](notes/verification_records.md)
identifies the completed run and labels older records. The manuscript is in
[`manuscript/main.pdf`](manuscript/main.pdf); its repair and re-audit record is
[`notes/manuscript_final_reaudit_20261126.md`](notes/manuscript_final_reaudit_20261126.md).
The [submission release](https://github.com/sahil280114/erdos513-sharp-constant/releases/tag/submission-2026-11-26)
provides a direct PDF download and source archives.

Maintained by **Sahil Chaudhary** ([sahil280114](https://github.com/sahil280114)),
with disclosed AI assistance. The original sharp theorem and proof strategy are
due to **Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer**; reused Lean
foundations and interval machinery are due to **Tejasvi Singh Tomar**.
See [ATTRIBUTION.md](ATTRIBUTION.md) for the exact contributions and licenses.
This repository supplies the complete formalization, the Section 9.2 correction
and a detailed manuscript of the verified mathematical arguments.

The completed proof is pinned at
`405289feb53fe7f74d7fdd1d3de09a0008deeb7a`; the revised manuscript is at
`9731b5a69705c3dc9f34ff6f22ca91b32f8de18d`. Later documentation and verification
reports identify the proof version they describe. The proposed statement directly
formalizes the original problem; the separate Formal Conjectures adapter is not
claimed. [Submission status](submission/READINESS.md) distinguishes preparation,
review and any eventual award decision.

<details>
<summary>Historical checkpoint before the completed proof (superseded)</summary>

The 25 November continuation completes all A/K bilateral localization and its
sharp spectral comparison, with no remaining localization premise. It also
integrates the separated-gap numerical comparison and proves the reflected
plateau-length bound and strict-cap knot construction. See
[`notes/continuation_20261125.md`](notes/continuation_20261125.md) for the exact
endpoints and remaining proof obligations. The universal upper bound is still open.

This package preserves the original mathematical proof, gives a separate local
correction, carries forward the independent exact-arithmetic audit, and contains
genuine Lean proofs of several substantial components. It does not yet contain
a theorem proving the complete sharp maximum-term result. A successful build of
the component library is not a proof of the full target.

</details>

## The proved result

For a transcendental entire function `f`, let `μ(r,f)` be the largest Taylor term
on the circle of radius `r` and let `M(r,f)` be the maximum modulus there. The
problem asks for

\[
B=\sup_f\liminf_{r\to\infty}\frac{\mu(r,f)}{M(r,f)}.
\]

Howe, Huffman, Kohlmeyer and Kruer claim the exact answer as the reciprocal of a
uniquely specified minimum in the He–Tang theta family, with an attaining entire
function. Their claimed value is approximately `0.5850788196745`. The independent
audit supports their argument after the correction in this package; that audit
is separate from the complete Lean proof.

`lean/Erdos513/Target.lean` defines `Erdos513.Target.SharpMaximumTermTheorem` using
the actual maximum term, maximum modulus, limit inferior and supremum. It includes
the minimizer equations, uniqueness in the stated box, the rigorous norm interval,
the exact value of `B`, and attainment. This proposition is proved by
`Erdos513.sharpMaximumTermTheorem` in `lean/Erdos513/SharpMaximumTerm.lean`.

## Package contents

| Path | Contents |
| --- | --- |
| `references/original/paper.pdf` | Unchanged original 27-page paper |
| `references/original/source/` | Unchanged TeX and ancillary tables |
| `references/original/source_manifest.json` | Original source hashes and byte counts |
| `correction/` | Separate explanation, patch, and explicitly corrected TeX copy |
| `audit/` | Complete independent Python/C++ audit and exact result records |
| `lean/` | Pinned Lean project proving the full sharp theorem |
| `manuscript/` | Expository manuscript, LaTeX sources and PDF |
| `notes/` | Scope, provenance, theorem maps and verification logs |
| `submission/` | Submission status, attribution and reproducibility evidence |
| `work_in_progress/` | Preserved unimported development sources, outside the verified build |
| `ATTRIBUTION.md` | Original solver, reused-code and new-work attribution |

## Build and audit the Lean proof

The project pins Lean `leanprover/lean4:v4.34.0` and Mathlib commit
`5ed2965256430c3649e86755f9576b54eca72435`.

On a machine with `elan` and the pinned toolchain available:

```sh
cd lean
lake exe cache get
lake build
lake env lean Erdos513/AxiomAudit.lean
```

From the repository root, `python3 -u scripts/verify_project.py` also checks
source integrity, the dependency revisions and the final theorem, and writes
the verification record. It replaces the generated logs and record, so preserve
any previous run you need before reproducing it.

`python3 -u run_lake.py ...` runs the same Lake command and can use the isolated
toolchain in the working environment. Local Mathlib packages, build products and
toolchain binaries are deliberately excluded from the distributable archive.
The dependency lock file is included.

The source audit is reproduced separately:

```sh
cd audit
python3 -u -m pip install -r requirements.txt
python3 -u run_checks.py --list
python3 -u run_checks.py
```

The numerical audit is not used as an axiom or an external oracle by Lean.
The separate `work_in_progress/` directory preserves any additional unfinished
or unintegrated source files. It is outside the verified Lean project and is
explicitly excluded from the successful aggregate-build and axiom-audit claims.

## Historical formalization boundary

<details>
<summary>Component status before completion on 26 November (superseded)</summary>

The proved modules cover the residue-classification correction, the discrete gap
argument, finite-window periodic closing, basic maximum-term and Fourier analysis,
the theta family, Section 3 finite certificates, and scalar inequalities in the
final comparison. Per-module notes state precisely which connections are proved.

The entire-family limit inferior and the cofinal consecutive exposed-index
construction are now proved. The complete Section 3 construction yields the
unconditional bound `100000000 / 170917143 < B`; see
`notes/formal_status.md` for the exact endpoint and dependency chain.

The actual sparse cyclic mean bound now applies to the corrected residue branch,
and periodic closing is proved for the actual infinite curvature profiles. The
42-box finite spectral certificate passes Lean's kernel checker. All seven raw
complex spectral sums have proved truncation-error bounds below `1e-12`, and the
finite certificates are now connected to the actual infinite spectral forms.
Their weighted Fourier sum is proved at least `(4/3)` times the actual mean-square
deviation for every positive period. The actual product remainders, the nonlinear
mean-test bound, the angular curvature certificates, and cancellation of the
mean linear variation from the critical equations also compile.
The complete local periodic-profile comparison now compiles: under the stated
theta critical equations, every permitted periodic perturbation reaches the
active value, and a perturbation staying under that cap must vanish. The same
lower bound is transferred to every already localized bilateral profile.
`ThetaRoot.exists_critical_triple_with_entire` now proves the existence and
uniqueness of the actual critical triple in the full stated box, its strict
norm enclosure `1.70917142 < A < 1.70917143`, and an actual transcendental entire
function whose limit inferior is `1/A`. The infinite-series derivative identities,
angular signs, numerical Newton certificates and contraction argument are all
proved. The reciprocal is proved at most `B`.

The coefficient-limit passage is also proved: arithmetic Fourier projections
preserve the cap, coefficientwise limits preserve the finite dual tests, and
positive Fejer kernels transfer the cap to the full Gaussian curvature profiles.
Bessel's inequality automatically puts every limiting curvature strictly inside
the unit disk. `LongArithmeticRuns.lean` now constructs these actual limits
from arbitrarily long equal-gap runs, including the eventually constant-gap
branch. Actual radial interpolation, zero-curvature endpoints, ordinary and
corrected virtual-circle bounds, and the reflected-average formula are also
proved. See `notes/curvature_fourier_limit.md` and
`notes/curvature_runs_and_radii.md`.

All three Section 8 surrogate norm families now have proved convexity, phase
invariance, monotonicity, triangle inequalities and Euclidean Lipschitz bounds.
The directed full-period angular quadrature bound is proved, including its
actual derivatives, Fourier energy and sample-rounding allowance. The complete
Section 6 plateau theorem now applies to the actual entire function and its
three knots: gauge normalization, deletion, coefficient transport, scalar and
matrix certificates are all discharged. The first Section 11 localization
applies to every capped bilateral profile. The complete A1--A4 chain and
actual two-angle phase synchronization now give, after one common conjugation,
`0.10 < |w_j| < 0.32` and phase parameter in `[0.6,1]`, preserving the original
cap. The annular support formula, its convexity and Lipschitz bound, and actual
product-sector propagation are proved. See `notes/surrogate_quadrature.md`,
`notes/plateau_actual_knots.md`, and `notes/arithmetic_localization_through_a4.md`.

The surrogate comparison framework now includes exact parameter interpolation,
rational phase and sample checks, and raw-row transport. One original S corner
has a complete proof of its actual positive integral margin. This is a concrete
certificate test, not acceptance of the full S/D tables. The mixed-gap branch
also has actual Fourier cancellation and a conditional global assembly;
remaining numerical comparisons and local gap premises are still explicit.

The missing conclusion of the sharp target is the universal upper bound
`B ≤ 1/A`. Its substantive remaining dependencies include the local gap
exclusions, directed comparison-table soundness, and the bilateral models'
sector and disk localization.
These obligations are not filled by assumptions or by an unproved main theorem.

</details>

## Original sources

- Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer,
  *The sharp constant in the Erdős maximum-term problem*,
  [Hexagon 2611.00583v1](https://hexagonmath.org/2611.00583v1), posted 18 November 2026,
  CC BY 4.0. This identifier is not an arXiv identifier.
- Tejasvi Singh Tomar,
  [maximum-term-bound, tag v4](https://github.com/tejasvi/maximum-term-bound/tree/v4),
  commit `2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1`, Apache 2.0.
  Reused modules provide analytic groundwork. Tomar's separate upper bound is
  `0.63005`, not the sharp theorem being formalized here.
- [Erdős Problem 513](https://www.erdosproblems.com/513).
- [JSP-000411 catalog](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0401-0500.md#JSP-000411).

See `ATTRIBUTION.md` for the exact credit and license boundaries.
