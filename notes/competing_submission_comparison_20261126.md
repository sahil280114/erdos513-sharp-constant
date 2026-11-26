# Read-only comparison with JSP-000411 submission #5640

Checked 26 November 2026. This is a source and evidence review, **not a Lean
rebuild, an independent kernel verification, or a priority adjudication**. No
public comment, dispute, claim, PR or message was sent. No competing code was
executed. Our Lean and manuscript sources were not changed.

## Result

Chan Tin Ping's [PR #5640](https://github.com/TheJustinSunPrize/awards/pull/5640)
is a substantive competing submission for the **same complete sharp result**.
The inspected source states the exact constant, root existence and uniqueness,
rigorous numerical enclosure, and attainment. It also supplies a mathematical
bridge to the Formal Conjectures formulation.

**The competing source explicitly corrects the same Section 9.2 residue
classification error addressed in our manuscript.** The absence of that detail
from its public README does not mean its proof inherits the printed error.
We found no basis in this review for claiming that the competing proof is
incorrect, incomplete, or invalid because of that error.

Its public verification records remain submitter-provided evidence. We have not
reproduced the Lean build or established the correctness of its entire proof.
Neither its priority over ours nor our priority over it is established here.

## Fixed versions and observed public status

| Item | Observation |
| --- | --- |
| PR | [TheJustinSunPrize/awards#5640](https://github.com/TheJustinSunPrize/awards/pull/5640) |
| Author/account | Chan Tin Ping / `ChanTinPing` |
| Original repository | [ChanTinPing/Erdos_513_Lean](https://github.com/ChanTinPing/Erdos_513_Lean) |
| Selected proof commit | [`8e1cd10237c99ef3b5afeda306f8eeff10f44761`](https://github.com/ChanTinPing/Erdos_513_Lean/commit/8e1cd10237c99ef3b5afeda306f8eeff10f44761) |
| Branch in the PR | `main` |
| Repository creation, GitHub metadata | 26 November 2026, 13:41:37 UTC |
| Commit author and committer date | 26 November 2026, 13:44:21 UTC; Git dates are editable |
| Source archive uploaded, GitHub metadata | 26 November 2026, 13:47:58–13:48:01 UTC |
| Release publication, GitHub metadata | 26 November 2026, 13:48:14 UTC |
| PR creation | 26 November 2026, 13:51:37 UTC (14:51:37 Amsterdam) |
| PR status during this review | Open; `merged_at` null; zero issue comments and zero review comments in the refreshed API record |
| Toolchain | Lean 4.35.0-rc3, commit `470d5ce1400764999581fd26d5d72b00d990b0f4` |
| Mathlib | `c55e6e786f49471c72fbddbec5415808896aec1e` |

Public metadata was read through GitHub's REST API and the pinned raw files.
The release is [jsp-000411-verified](https://github.com/ChanTinPing/Erdos_513_Lean/releases/tag/jsp-000411-verified).
Repository creation alone does not establish when a particular complete proof
was publicly available; the source archive and its pinned hash are stronger
version-specific evidence. The completeness and correctness of that version
still require verification.

## Mathematical statement comparison

Their [Statement.lean](https://github.com/ChanTinPing/Erdos_513_Lean/blob/8e1cd10237c99ef3b5afeda306f8eeff10f44761/Erdos513/Statement.lean)
defines `Erdos513.ExactValueClaim`. Our corresponding proposition is
`Erdos513.Target.SharpMaximumTermTheorem` in `lean/Erdos513/Target.lean`.

| Requirement | Comparison from source inspection |
| --- | --- |
| Function class | Both use entire complex functions that disagree with every complex polynomial function |
| Taylor coefficients | Both use the iterated derivative at zero divided by the factorial |
| Maximum term and modulus | Both take the term supremum and the supremum of the norm on the complex circle |
| Optimization order | Both take the supremum over functions of each function's radius limit inferior; neither target interchanges those operations |
| Parameter box | Both use q in [0.28010, 0.28040], t in [0.43450, 0.43472], y in [0.633, 0.643] |
| Root equations | Both use the same y-stationarity, equal-value and derivative-determinant equations |
| Uniqueness | Both require uniqueness throughout the stated box |
| Norm enclosure | Both assert 1.70917142 < A < 1.70917143 |
| Sharp value | Both assert B = 1/A |
| Attainment | Both use the He–Tang family and assert that its actual ratio limit inferior equals the sharp value |

The triangular exponents are written with integer division in the competing
source and binomial coefficients in ours. Its squared norm is written using
the square of the complex norm; ours uses `Complex.normSq`. These inspected
formulas represent the same mathematical objects. **No cross-project Lean
equivalence theorem was constructed in this review.**

The competing
[terminal file](https://github.com/ChanTinPing/Erdos_513_Lean/blob/8e1cd10237c99ef3b5afeda306f8eeff10f44761/Erdos513/Section12JSP000411ExactAttainedC60RegularGraft.lean)
declares the unconditional endpoint
`Erdos513.jsp000411_exact_value_c60_regular_graft`. Its body supplies three
previously proved certificate interfaces to the final assembly. Inspection of
this file alone cannot verify those imported dependencies; the source archive
contains them.

The additional endpoint
`Erdos513.FC513.jsp000411_canonical_exact_attained_c60_regular_graft` uses the
[canonical bridge](https://github.com/ChanTinPing/Erdos_513_Lean/blob/8e1cd10237c99ef3b5afeda306f8eeff10f44761/Erdos513/FC513CanonicalBridge.lean).
The archive's `FC513Algebraic.lean` supplies an explicit argument that an entire
function algebraic over the polynomial-function algebra has polynomial growth
and is therefore polynomial. The bridge then identifies the function class,
positive-radius ratio and optimization constant. This is substantive source
for an equivalence; it has not been independently compiled by us. Our external
Formal Conjectures bridge remains unproved and should not be advertised as
already equivalent in Lean.

## Source availability and independently checked integrity

The repository contains review extracts, while the complete source graph is in
the [release archive](https://github.com/ChanTinPing/Erdos_513_Lean/releases/download/jsp-000411-verified/c60-compatible-git-source.tar.xz).
We checked its advertised size before downloading, then inspected it as data.

- Downloaded size: **82,491,708 bytes**.
- Computed SHA-256:
  `a14535aac2e7a13d8fb2bf2d0282c3a549a34c5ae41a9ab0cb0734622f22980d`.
- That digest matches the
  [source receipt pinned to the selected commit](https://github.com/ChanTinPing/Erdos_513_Lean/blob/8e1cd10237c99ef3b5afeda306f8eeff10f44761/verification/SOURCE-RECEIPT.json).
- The archive contains **66,667 Lean source files**, totaling **597,803,729
  bytes**, plus `SELECTION.json` and `MATHLIB-TARGETS.txt`.
- Every source file named in `SELECTION.json` was present and matched its
  declared SHA-256. No missing project import was detected by a simple
  line-based scan; this is not a Lean import-parser verification.
- A whole-source token scan for `sorry`, `admit`, `axiom`, `native_decide`,
  `skipKernelTC`, `trustCompiler` and `ofReduceBool` found four occurrences,
  all in explanatory comments. It found no placeholder declaration or proof
  using those tokens. This is a limited text check, not a semantic axiom audit.

The material is therefore more than a statement-only repository or a missing
archive reference. These integrity checks establish availability and consistency
with the selected manifest, not correctness of the proof graph.

## The printed Section 9.2 error is explicitly repaired there too

All paths in this subsection are inside the hash-checked release archive, not
necessarily individually published as GitHub browser files.

1. `Erdos513/Section8ShortRelations.lean` enumerates the nine normalized short
   relations, including `sum21` for 2u+v=0 and `sum12` for u+2v=0 modulo D.
2. `Erdos513/Section8ShortPattern.lean`, theorem `peak_short_pattern`, sends
   **both same-sign relations to the sparse k=3 branch**. Its pattern describes
   the original residues as a translate and permutation of {0,j,3j}.
   For u+2v=0 its witnesses use base v and step -v, the same affine-reflection
   mechanism underlying our correction.
3. The same file proves `same_sign_twelve_can_be_sparse_not_AP`, exhibiting
   **D=11, u=9, v=1** as sparse but not an arithmetic progression. Our correction
   uses **D=13, u=1, v=6**. The different example does not change the underlying
   error being repaired.
4. Its `pattern_period` proves that an annihilator of the normalized step also
   annihilates both original residues. This carries the needed order control.
5. `Section8AllPairsSparsePattern.lean`, theorem
   `allPairsCyclic_of_sparse_pattern`, supplies the all-pairs bound when an
   original residue has order at least ten. `Section8AllPairsComplete.lean`
   applies it through `strict_peak_sparse_impossible`.
6. `Section8FixedSelection.lean` dispatches its sparse branch to this theorem;
   `Section9StrictPeakDistinctComplete.lean` uses that dispatch in the strict-peak
   exclusion feeding the final proof.

These are actual source declarations and uses, not an inference from the PR
description. They provide no basis for claiming that only our formalization
accounts for the Section 9.2 error. This review does not determine independent
discovery dates or authorship priority for either repair.

## Verification claims and their limits

The pinned
[final receipt](https://github.com/ChanTinPing/Erdos_513_Lean/blob/8e1cd10237c99ef3b5afeda306f8eeff10f44761/verification/C60-LEAN-RESULT.json)
reports 66,667 selected and checked modules, no failures, terminal exit code 0,
and only `propext`, `Classical.choice` and `Quot.sound` for the two endpoints.
The [terminal transcript](https://github.com/ChanTinPing/Erdos_513_Lean/blob/8e1cd10237c99ef3b5afeda306f8eeff10f44761/verification/C60-TERMINAL.log)
contains those axiom lists.

The final summary has **`fresh: 0`**. Inspection of its replay script shows that
this counts receipts reused after source/dependency/output/log hash checks. The
accompanying endpoint-scope record documents an earlier 66,665-module run and
subsequent direct checks after a scope repair. Consequently, the reported final
summary should not be described as an entirely fresh compilation in that
invocation. Reuse is not itself a defect. The source-package receipt's
`kernel_run: false` describes that package record; it is not by itself evidence
that the later reported replay did not check proofs.

We ran neither the replay script nor Lean on these sources, and did not inspect
every mathematical proof step or every generated certificate's semantics.
The report therefore records **source consistency and the actual self-reported
verification level**, without endorsing or rejecting the competing theorem.

## Priority and implications for our submission

The current awards repository remained at
`f6ef7124a8569d2549c2614c6cf64e8da9b32d5e` when rechecked. Its
[priority rules](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/docs/award-process.md#lean-formalization-or-both-roles)
compare verified complete selected commits with corroborating public history.
PR opening order alone is not controlling, and editable Git dates alone are
insufficient.

Our completed proof commit is
`405289feb53fe7f74d7fdd1d3de09a0008deeb7a`, locally dated 26 November 2026,
12:21:04 UTC; our completed verification record is stamped 12:18:31 UTC.
These local dates precede the competing public PR and release timestamps, but
**this review has not established independent public evidence that our complete
proof was available at those earlier times**. Nor does a competing repository's
creation date establish its earliest possible complete private work. Preserve
all existing history and evidence and report these distinctions honestly.

Recommended wording for our submission:

> Related PR #5640 claims the same sharp theorem through another formalization.
> Our submission provides our completed proof, corrected manuscript and the
> documented contribution history. We request verification and attribution review
> without asserting that PR order or local Git timestamps settle priority.

Do not challenge the competing proof merely because it cites the original paper,
uses a source archive, has a larger module count, or does not highlight the repair
in its README. Any future challenge must identify an actual reproducible defect
or specific corroborated priority evidence. No such defect was established here.

Public source receipts, archive metadata and inspection files are retained locally
under `/tmp/erdos513-competing-source-review-20261126/` for this session. This
document contains the stable URLs and hashes needed to retrieve the same version.
