## Submission type

- [x] Mathematical solver information
- [x] Lean proof or formalization author information

This submission supplies a complete corrected exposition and Lean formalization
of Erdős Problem 513. It preserves the original mathematical authorship of Howe,
Huffman, Kohlmeyer and Kruer and identifies Sahil Chaudhary's correction,
alternative verified arguments and AI-assisted formalization separately.
It requests verification and attribution review; it does not assert prize
priority or an award entitlement.

## Problem

- **Problem:** JSP-000411, **Erdős Problem 513**, not Erdős Problem 411.
  [Original question](https://www.erdosproblems.com/513), citing Erdős,
  *Some unsolved problems* (1961), p.249.
- **Catalog change:** update only the permitted fields of JSP-000411 in
  `problems/catalog-0401-0500.md` to record the sharp solution, correction,
  original proof repository and contributors, subject to review. Index,
  eligibility, candidate and award records remain for maintainers.
- **Mathematical source:** Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam
  Kruer, [*The sharp constant in the Erdős maximum-term problem*](https://hexagonmath.org/2611.00583v1),
  version 1, posted 18 November 2026; Theorem 1.1, printed p.1. The original
  source is preserved unchanged, with its CC BY 4.0 attribution.
- **Complete corrected exposition:** Sahil Chaudhary,
  [*The sharp constant in the Erdős maximum-term problem: a corrected and formally verified proof*](https://github.com/sahil280114/erdos513-sharp-constant/blob/9731b5a69705c3dc9f34ff6f22ca91b32f8de18d/manuscript/main.pdf),
  Revision 2, 26 November 2026, 91 pages. Theorem 2.7 (printed p.7) is the exact
  target. The Section 9.2 correction and the alternative arguments actually used
  by Lean are presented in detail; original mathematical credit is retained.
  The [direct PDF download](https://github.com/sahil280114/erdos513-sharp-constant/releases/download/submission-2026-11-26/main.pdf)
  was checked byte-for-byte against the manuscript commit above.
- **Correction documentation:** [counterexample and repair](https://github.com/sahil280114/erdos513-sharp-constant/blob/9731b5a69705c3dc9f34ff6f22ca91b32f8de18d/correction/CORRECTION.md).
  The same-sign residue relation routes to a sparse pattern rather than an
  arithmetic progression. The correction is not presented as approved by HHKK.

**Related submissions and overlap.** [PR #5640](https://github.com/TheJustinSunPrize/awards/pull/5640)
is another submission of the complete sharp result using a different Lean
development. Our source comparison found that it also repairs the same
Section 9.2 classification error. We do not allege that its proof inherits
that error or that our correction is unique. Its additional Formal Conjectures
bridge is not claimed by this repository. Our comparison is a source review,
not an independent compilation of that proof. Please assess the complete
versions and attribution under the published rules. We have not established
an earlier public completion timestamp for our proof; local Git dates and
earlier local build logs alone are not offered as conclusive priority evidence.

[PR #2298](https://github.com/TheJustinSunPrize/awards/pull/2298) describes a
scoped component rather than a full solution. [PR #3182](https://github.com/TheJustinSunPrize/awards/pull/3182)
maps this catalog ID to the different Erdős Problem 411. Both are linked to
preserve relevant submission context, not as competing verified sharp results.

## Formal statement

- **Statement:** [`Erdos513.Target.SharpMaximumTermTheorem`](https://github.com/sahil280114/erdos513-sharp-constant/blob/405289feb53fe7f74d7fdd1d3de09a0008deeb7a/lean/Erdos513/Target.lean).
- **Proof:** [`Erdos513.sharpMaximumTermTheorem`](https://github.com/sahil280114/erdos513-sharp-constant/blob/405289feb53fe7f74d7fdd1d3de09a0008deeb7a/lean/Erdos513/SharpMaximumTerm.lean).
- **Origin:** an explicit proposed statement corresponding to HHKK Theorem 1.1,
  requiring organizer statement-correspondence review. No prior maintainer
  approval is asserted.
- **Mathematical review status:** the accompanying manuscript and statement have
  undergone documented AI-assisted source audits; organizer review and an
  independent human mathematical review are not asserted complete.

The foundational [`Mt51a` definitions](https://github.com/sahil280114/erdos513-sharp-constant/blob/405289feb53fe7f74d7fdd1d3de09a0008deeb7a/lean/Erdos513/Tomar/Statement.lean)
use the actual complex Taylor coefficients, the supremum over all natural-number
terms, and the supremum of the norm over the circle. The admissible functions
are complex differentiable everywhere and disagree with every polynomial.
`B` is the supremum over that entire class of each function's radius limit
inferior of `μ/M`. The ratio is eventually in `(0,1]`, and the class is
nonempty, so the real supremum and limit inferior have their intended meaning.

The theorem has **no hypotheses**. It proves existence and uniqueness of the
critical triple in the exact box
`[0.28010,0.28040] × [0.43450,0.43472] × [0.633,0.643]`, the original three
infinite-series derivative equations, `1.70917142 < A < 1.70917143`, exact
equality `B = 1/A`, and attainment by the actual transcendental entire He–Tang
function. The universal bound covers every admissible entire function, not
only that family. Uniqueness is asserted in the stated parameter box, not as
a classification of all extremizing functions.

The proof works directly with the bounded-ratio formulation in the original
question. Manuscript Lemma 2.4 (printed p.6) explains its mathematical equivalence
with HHKK's reciprocal extended-real limit superior. The separate
`Transcendental ℂ[X] f` interface in the Formal Conjectures reference has not
been connected by a Lean adapter; we do not claim to fill that external
placeholder. The [detailed statement map](https://github.com/sahil280114/erdos513-sharp-constant/blob/ea95c011133a24b08f3b11b38a48916e71d23453/notes/statement_mapping.md)
and [source-review report](https://github.com/sahil280114/erdos513-sharp-constant/blob/ea95c011133a24b08f3b11b38a48916e71d23453/notes/submission_statement_review_20261126.md)
give the definitions and checks.

## Proof submission

```json
[
  {
    "repository": "https://github.com/sahil280114/erdos513-sharp-constant",
    "branch": "continuation/upper-bound",
    "commit": "405289feb53fe7f74d7fdd1d3de09a0008deeb7a"
  }
]
```

The selected commit is the completed proof version in the original repository.
The later manuscript and submission-documentation commits are linked separately.
The endpoint in `lean/Erdos513/SharpMaximumTerm.lean` instantiates the final
assembly with the proved peak exclusion; the drop and reversed rise-flat
exclusions and arithmetic comparison are already discharged. The universal
bound is combined with the root theorem and entire-function attainer.
`lean/Erdos513/AxiomAudit.lean` checks that the final declaration has exactly
the stated target type and checks transitive axiom dependencies.

## Reproduction

- Lean: **`leanprover/lean4:v4.34.0`**, pinned in
  [`lean/lean-toolchain`](https://github.com/sahil280114/erdos513-sharp-constant/blob/405289feb53fe7f74d7fdd1d3de09a0008deeb7a/lean/lean-toolchain).
- Mathlib: **`5ed2965256430c3649e86755f9576b54eca72435`**. All nine Git
  dependencies are pinned in
  [`lean/lake-manifest.json`](https://github.com/sahil280114/erdos513-sharp-constant/blob/405289feb53fe7f74d7fdd1d3de09a0008deeb7a/lean/lake-manifest.json).
- Full source/build instructions:
  [`HANDOVER_NEXT_AGENT.md`](https://github.com/sahil280114/erdos513-sharp-constant/blob/9731b5a69705c3dc9f34ff6f22ca91b32f8de18d/HANDOVER_NEXT_AGENT.md#6-build-and-verify-from-scratch).
  The certificate-heavy build needs substantial resources: the handover
  recommends roughly 128 GB RAM and 100 GB free disk. Adjust parallelism to
  available memory.

From a fresh directory with Git, Python 3 and elan installed:

```sh
git clone --branch continuation/upper-bound https://github.com/sahil280114/erdos513-sharp-constant.git
cd erdos513-sharp-constant
git checkout 405289feb53fe7f74d7fdd1d3de09a0008deeb7a
cd lean
lake exe cache get
LEAN_NUM_THREADS=24 python3 -u run_lake.py build
cd ..
python3 -u scripts/verify_project.py
cd lean
python3 -u run_lake.py env lean Erdos513/ContinuationAxioms.lean
```

The final command includes `#check` and `#print axioms` for the endpoint.
The [recorded output](https://github.com/sahil280114/erdos513-sharp-constant/blob/405289feb53fe7f74d7fdd1d3de09a0008deeb7a/notes/continuation_axioms.txt)
is:

```text
Erdos513.sharpMaximumTermTheorem : Erdos513.Target.SharpMaximumTermTheorem
'Erdos513.sharpMaximumTermTheorem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The verifier checks the locked dependency checkouts, scans the aggregate import
closure for proof placeholders and prohibited bypasses, builds the project,
audits imported project theorem axioms, and checks source hashes remain unchanged.
The original source copies and licenses are preserved. The non-imported external
reference text containing its original placeholder is not part of the proof.

## Pre-submission verification

The [completed build record](https://github.com/sahil280114/erdos513-sharp-constant/blob/405289feb53fe7f74d7fdd1d3de09a0008deeb7a/notes/build_verification.json)
was generated on **26 November 2026 at 12:18:31 UTC**. It records a successful
incremental build, the exact full target proved, 5,816 local imported modules,
447,281 audited project theorem declarations and only the three standard axioms.
The later source review recomputed all 5,816 imported source hashes and found
them unchanged. This does not turn the historical run into a clean rebuild.

**Fresh reproduction:** A clean rebuild of proof commit `405289feb53fe7f74d7fdd1d3de09a0008deeb7a` is running in a new source directory on the existing build VM. No project `.olean` files were present at the start; only the pinned library dependency cache was reused. This additional run is still in progress, and no successful result is claimed for it yet. Its eventual result will be recorded separately from the successful historical run above.

The manuscript audit and source review were AI-assisted. Neither is represented
as organizer verification, an independent human referee report or a separate
proof-kernel implementation. The optional prize `lean-verify` workflow is not
claimed as completed. Supporting reports are evidence for review, not approval
of correctness, priority or attribution by the prize organizers.

## Attribution

- **Original mathematics:** Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam
  Kruer, including the sharp theorem, parameter characterization and overall
  strategy. The He–Tang extremal family and Clunie–Hayman antecedent retain the
  citations in the manuscript.
- **Submitted contribution:** Sahil Chaudhary (`sahil280114`) directed and
  completed this AI-assisted formalization and prepared the corrected exposition,
  Section 9.2 repair and alternative verified arguments. ChatGPT/OpenAI and
  Claude/Anthropic assistance is disclosed; AI-produced commits and existing
  provenance are preserved.
- **Reused Lean work:** Tejasvi Singh Tomar's `maximum-term-bound` foundations
  and interval machinery, from tag `v4`, commit
  `2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1`, under Apache 2.0. The exact derived
  modules and modifications are documented; this submission does not claim
  authorship of those foundations.
- **Contribution evidence:** [attribution record](https://github.com/sahil280114/erdos513-sharp-constant/blob/ea95c011133a24b08f3b11b38a48916e71d23453/ATTRIBUTION.md),
  original repository history, manuscript author statement and file-level notices.
  Any additional mathematical-solver recognition is requested for the specific
  correction and alternative arguments, without displacing the original authors'
  contribution or asserting exclusive discovery of the correction.
- **Independent verifiers:** no independent human verifier is claimed. The
  reported build and AI-assisted reviews are described at their actual scope.

## Submission checklist

- [x] The PR diff changes only the permitted JSP-000411 catalog fields.
- [x] The public selected commit contains the complete proof, without placeholders
  or extra unproved assumptions replacing required steps.
- [x] The complete mathematical solution, review status and separate mathematical
  and formalization contributions are linked above.
- [x] The original public repository, named branch, complete SHA, statement map,
  build commands, axiom output and contribution evidence are available.
- [x] The awards-repository diff contains no proof source, archives, binaries,
  vendored dependencies or private identity/contact/payment information.
