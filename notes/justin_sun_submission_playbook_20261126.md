# Erdős 513 submission playbook and comparison of public submissions

Research date: 26 November 2026, Europe/Amsterdam. Research only: nothing was
published, pushed, submitted or sent to another person. Lean and manuscript
sources were not changed. This document updates the earlier submission-process
memo, especially its search for competing submissions.

Rules snapshot: TheJustinSunPrize/awards at
`f6ef7124a8569d2549c2614c6cf64e8da9b32d5e`, also the remote main revision when
checked. Public PR and issue statuses were obtained from GitHub's REST API;
the new PR below was not yet available through the web-search reader.
The sanitized API status and discussion links are retained in
[`justin_sun_submission_research_snapshot_20261126.json`](justin_sun_submission_research_snapshot_20261126.json).

## 1. New, material finding: another full submission for our problem

[PR #5640](https://github.com/TheJustinSunPrize/awards/pull/5640), by
**Chan Tin Ping**, was opened on **26 November 2026 at 13:51:37 UTC
(14:51:37 Amsterdam)**. It claims a complete sharp Lean formalization of
Erdős 513, including the exact constant, parameter existence and uniqueness,
attainment, and a bridge to the Formal Conjectures formulation.

At the research snapshot it was **open, unmerged, with no visible issue comments
or submitted reviews**. Its verification claims are the submitter's claims;
we have not compiled or independently audited that proof.

| Item | Public submission |
| --- | --- |
| Original repository | [ChanTinPing/Erdos_513_Lean](https://github.com/ChanTinPing/Erdos_513_Lean) |
| Selected commit | `8e1cd10237c99ef3b5afeda306f8eeff10f44761` |
| Branch | `main` |
| Commit date reported by GitHub | 26 November 2026, 13:44:21 UTC; an editable Git date is not independent priority evidence |
| Repository creation recorded by GitHub | 26 November 2026, 13:41:37 UTC; this dates repository creation, not necessarily proof completion |
| Main target claimed | `Erdos513.jsp000411_exact_value_c60_regular_graft` |
| Statement claimed | `Erdos513.ExactValueClaim` |
| Toolchain | Lean 4.35.0-rc3; Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e` |
| Source packaging | Selected extracted files in Git; complete source in a release archive, with hash receipts |
| Self-reported verification | 66,667 modules replayed, zero failures; only the three standard axioms at both endpoints |
| Attribution | HHKK mathematics; Tomar foundations; Chan Tin Ping's AI-assisted formalization |

The [pinned README](https://github.com/ChanTinPing/Erdos_513_Lean/blob/8e1cd10237c99ef3b5afeda306f8eeff10f44761/README.md)
also describes a 25-leaf two-variable Section 6 certificate. We inspected the PR,
README and commit metadata, not the full source archive or mathematical coverage.
Neither a defect nor acceptance has been established by this research.

**Consequence for us:** do not assert that ours is the first complete formalization
or that formalization award priority is secured. Our recorded build predates this
PR opening, but a local build timestamp does not by itself establish independently
checkable public priority. Compare complete verified versions and public evidence,
not PR dates, module counts or confidence in either author's description.

## 2. Which process applies

**Erdős 513 is JSP-000411.** JSP numbers are not Erdős numbers. The merged
[catalog entry](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0401-0500.md#JSP-000411)
still lists Open, Lean proof No, Eligible to claim No. No JSP-000411 candidate
or award appears in the inspected registers. Those records do not imply an
absence of pending submissions.

JSP-000411 is absent from the
[50-problem MathDB pilot](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/mathdb-pilot.md).
Use the **legacy GitHub contribution PR followed by the personal claim process**.
The pilot's separate Exposition category and no-merge claim route do not currently
apply. Recheck migration status immediately before any future submission.

The [general selection rules](https://www.hejustinsun.com/prize/rules), §§3 and 5,
permit human–AI work and do not require prior journal publication. They specify
70% for the mathematical solver and 30% for the formalizer, with both roles
possible for one entity; a joint award may be considered for independent solutions
within the same evaluation window. None of that guarantees a role, amount or
joint award here. Non-Pinnacle allocations are determined on review.

For concrete upload, identity and timing steps, use the current repository's
detailed operational instructions. Some general website wording is broader or
different: in particular, it must not be read as permission to upload proof source
into the awards repository, skip its verification review, or start the review
clock at PR merge. Any material unresolved policy conflict needs organizer
clarification; we have not contacted them.

## 3. Exact sequence when submission is authorized

1. **Prepare a public original proof repository and fixed manuscript.** Preserve
   source history, licenses and credits. Identify Sahil's account and its connection
   to the AI-assisted work. Freeze the proof on a named branch at a full 40-character
   SHA; separately pin any later manuscript or report version. The full mathematical
   solution and Lean evidence may be presented together. The original mathematical
   authors do not need to register or claim an award first.
2. **Fork TheJustinSunPrize/awards and edit only the existing JSP-000411 catalog
   entry.** External contributors may update Current status (including proof
   contributors), Lean proof, Attribution basis and Publication details. Leave
   index, eligibility, candidate and award administration to maintainers. Link
   proof materials externally; do not add Lean source, dependencies, archives or
   binaries to this PR. See the
   [contribution instructions](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/CONTRIBUTING.md#external-solver-and-lean-submissions).
3. **Complete the current PR template with the evidence in Section 4 below.**
   Include the manuscript and HHKK source, mathematical review status, exact target,
   reproducible version, attribution and related PR #5640. Explain our specific
   correction and alternative verified arguments. Do not describe a self-check as
   organizer acceptance. Submit only for our own documented contribution.
4. **Respond to mathematical, statement-correspondence, Lean and attribution
   review.** Mathematical review must pass; maintainers independently reproduce
   verification before accepting the Lean proof. Successful compilation alone
   does not establish statement fidelity, priority or entitlement. A self-check
   report and the recommended `lean-verify` skill are optional. We have not run
   that skill in this research session. See the
   [verification guide](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/docs/verification.md).
5. **After the contribution PR merges, open the personal award claim.** Use the
   [claim form](https://github.com/TheJustinSunPrize/awards/issues/new?template=claim-award.yml)
   with title `[Award claim] JSP-000411`, from the claimant's own GitHub account.
   A pending PR or proof repository alone does not satisfy this step. An existing
   premature claim should be updated, not duplicated. The recorded-solver exception
   does not waive the merged-PR requirement for a Lean claim.
6. **Send the required identity email after opening the claim.** From the follow-up
   address entered in the issue, write to **thejustinsunprize@hejustinsun.com**,
   linking the claim and merged PR. Include the applicant's name, problem, role,
   proposed identity method and corroborating public records. Use the
   [official email template](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/docs/award-process.md#email-template).
   Private identity and payment/delivery details go by email. A newly supplied
   email address alone is not sufficient identity evidence.
7. **Candidate notice, review and confirmation follow.** Maintainers publish each
   accepted role in the candidate register; that role's 14-full-day clock begins
   at its public notice, not at PR opening, merge or claim submission. Claims and
   identity checks may run alongside it. Relevant pending PRs and unresolved
   challenges must be resolved before completion. An accepted replacement begins
   a new period for the affected role; an unsuccessful challenge does not. Written
   recipient confirmation and identity checks precede the confirmed award record
   and delivery. Merge or an elapsed clock is not an award.

Steps 5–7 are described in the
[current award process](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/docs/award-process.md).

## 4. What the PR and later claim must contain

Use the live
[PR template](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/.github/PULL_REQUEST_TEMPLATE.md)
when eventually opening it. This is an evidence checklist, not a submitted draft.

| Evidence | Our corresponding material or preparation needed |
| --- | --- |
| Original problem and requested catalog change | Erdős 513, JSP-000411; link the original problem and exact source location |
| Complete mathematical proof | Public fixed version of `manuscript/main.pdf` and its TeX; HHKK original and correction documentation; exact theorem/pages and current review status |
| Formal statement and fidelity | `lean/Erdos513/Target.lean`, `Erdos513.Target.SharpMaximumTermTheorem`; explain definitions, quantifiers, transcendence, maximum term/modulus, supremum and liminf, all cases and exact conclusion |
| Proved endpoint | `lean/Erdos513/SharpMaximumTerm.lean`, `Erdos513.sharpMaximumTermTheorem`; explain its complete assembly into the statement |
| Original proof source | Public repository URL still to be established; branch `continuation/upper-bound`; completed proof commit `405289feb53fe7f74d7fdd1d3de09a0008deeb7a` |
| Compiler and dependencies | `lean/lean-toolchain`: Lean 4.34.0; `lean/lake-manifest.json`: Mathlib `5ed2965256430c3649e86755f9576b54eca72435` and remaining pinned dependencies |
| Reproduction | Clean-clone setup/build/endpoint-audit commands, realistic memory/disk/time requirements from `HANDOVER_NEXT_AGENT.md` |
| Axiom evidence | `notes/continuation_axioms.txt`; target uses `propext`, `Classical.choice`, `Quot.sound` |
| Existing verification evidence | `notes/build_verification.json`, generated 26 November 2026 at 12:18:31 UTC; 5,816 local modules and 447,281 theorem declarations audited; identify the exact checked sources |
| Later manuscript/audit version | Current commit `9731b5a69705c3dc9f34ff6f22ca91b32f8de18d`; `notes/verification_records.md` and final manuscript reaudit distinguish evidence from fresh compilation |
| Authorship and scope | `ATTRIBUTION.md`, HHKK/Tomar attribution, precise correction and proof-development contributions, actual AI assistance and account connection |
| Related submissions | #5640; #2298 and #3182 with the scope/identifier distinctions below; no unsupported priority assertion |

Our statement is proposed for review. The template permits that; it does not
universally require a Formal Conjectures wrapper. Our separate bridge is not
proved and must not be advertised as complete. Reviewers must still establish
that our definitions and conclusion faithfully answer the original problem.

The existing handover gives these commands from a fresh clone with elan:

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=24 python3 -u run_lake.py build
cd ..
python3 -u scripts/verify_project.py
cd lean
python3 -u run_lake.py env lean Erdos513/ContinuationAxioms.lean
```

The handover recommends approximately 128 GB RAM and 100 GB free disk, with
parallelism capped for available memory. These are recorded project instructions,
not a new build executed during this research. The completed run used incremental
builds on one machine; a fresh independent rebuild remains valuable. It is not
listed as a mandatory applicant self-check before opening the PR. Do not label
the manuscript audit or this research as a second-machine Lean verification.

The later claim form requests the catalog link, merged submission PR, chosen
personal role, original proof repository for the Lean role, a **public** follow-up
email, contribution/attribution clarification, related claims or conflicts and
declarations. A public description of the identity method is optional; identity
verification itself is required. Each co-contributor applies personally, preserving
joint credit. See the
[form](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/.github/ISSUE_TEMPLATE/claim-award.yml)
and [attribution requirements](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/docs/attribution.md).

## 5. Actual submissions and what their outcomes teach us

| Case | Observed record | Practical lesson |
| --- | --- | --- |
| [#5640, Erdős 513](https://github.com/TheJustinSunPrize/awards/pull/5640) | New open full-proof claim; no public review outcome or merge in the snapshot | Compare exact statements, complete sources and independently checkable public history before making any priority claim |
| [#289, Erdős 97](https://github.com/TheJustinSunPrize/awards/pull/289) | Mathematical solution and Lean proof; verification accepted; merged 28 October; three equal coauthors recorded for both roles | A joint manuscript-plus-Lean submission works; exact scope and all coauthors must remain clear |
| [#5506, associated personal claim](https://github.com/TheJustinSunPrize/awards/issues/5506) | Closed 19 November after the award register recorded Liam Kruer, Jensen Kohlmeyer and Liam Price | Personal claims follow the contribution review; coauthorship is not erased by who submits the PR |
| [#445 / claim #447, Erdős 841](https://github.com/TheJustinSunPrize/awards/issues/447) | Accepted proof, then proposed priority withdrawal, then correction of that withdrawal; ultimately an award record | An older repository's intermediate theorems plus an external mathematical deduction were insufficient evidence of an older complete Lean proof |
| [#846, Erdős 227](https://github.com/TheJustinSunPrize/awards/pull/846) | Open, unmerged; dedicated reproduction package explicitly preserves earlier mathematical and Lean credit | Useful model for transparent reuse and scope wording, but not evidence that packaging alone earns a formalization award |
| [#2298, JSP-000411](https://github.com/TheJustinSunPrize/awards/pull/2298) | Closed without merge; body explicitly limits itself to scoped instances and disclaims a full solution | Partial formalization is not a competing verified full sharp theorem; do not copy its obsolete submission layout |
| [#3182, JSP-000411 label](https://github.com/TheJustinSunPrize/awards/pull/3182) | Closed without merge; body maps the JSP ID to Erdős 411, a different problem | Verify the actual mathematical statement; matching a catalog number in a title is insufficient |
| [#5617, Erdős 469 priority dispute](https://github.com/TheJustinSunPrize/awards/issues/5617) | Open dispute citing public forum timestamps and original sources; no resolution visible in inspected comments | Evidence of public availability and derivation matters; an allegation is not an adjudicated priority result |

For #289, the comments also document removing an unauthorized index edit while
retaining the catalog contribution. The accepted theorem is explicitly scoped to
Erdős 97, without extending its claim to the stronger Erdős 96 question. Its
coauthors confirmed attribution from their own accounts.

The full sequence in #447 is particularly relevant. On 2 November a reviewer
first proposed displacement by an earlier repository. The claimant asked for the
exact historical Lean derivation of the final conclusion. The reviewer then
acknowledged that the final implication had only been supplied mathematically,
and that withdrawal was premature. The 19 November closing comment confirms
the original claimant's award-register entry. Read the entire discussion, not
only the withdrawal comment in PR #445.

The [award register](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/awards/README.md)
records review dates 30 October–13 November for #289 and #445's roles, whereas
both contribution PRs merged on 28 October. This illustrates the public-notice
clock. An award-register entry is not independent evidence of payment delivery.

## 6. Priority, credit and our remaining preparation

Priority uses verified complete selected proof commits in original repositories,
supported by independently checkable public history. The first PR is not
automatically the winner; editable Git dates alone do not establish completion.
Later reports may document an earlier fixed proof commit if that distinction is
explicit. A later valid proof does not automatically displace an earlier accepted
one. See the [priority procedure](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/docs/award-process.md#lean-formalization-or-both-roles).

Our proposed contribution remains the completed AI-assisted formalization, the
documented Section 9.2 repair and alternative verified mathematical arguments.
Preserve HHKK's theorem/strategy credit, He–Tang and other antecedents as recorded
in the manuscript, and Tomar's reused Lean foundations. Explain any solver-role
request by the precise mathematical correction; do not presume the repair assigns
the entire mathematical award to us. Likewise, completion of our formalization
does not settle competition with #5640 or make every reused Lean line our work.

Before an actual submission:

- Establish the original public repository/account and accurate contribution
  evidence. No remote is currently configured in this checkout; no corroborating
  public completion date for our proof was established by this research.
- Refresh `submission/READINESS.md`, `submission/record.json` and the stale status
  paragraph in `notes/statement_mapping.md`. They still describe an incomplete
  target; keep the genuine remaining external-statement bridge limitation.
- Freeze and clearly relate the proof, manuscript and verification-report commits.
  Use public fixed-version links, not local paths, in the eventual PR.
- Finish a precise problem-to-statement correspondence account. Pursue the
  recommended fresh reproduction and independent mathematical statement review
  without pretending they have already occurred.
- Compare #5640's complete endpoint and provenance. Its correctness and priority
  relative to ours remain unresolved; this research is not that proof audit.
- Recheck the live rules, pilot scope, PRs and candidate register immediately
  before submission. Use the current template, and review the publication package
  for private material and third-party licensing.

No public action has been taken. This file is a local research deliverable, not
an award application or a finding that either formalization has prize priority.

## Sources and reuse notice

Operational guidance above is paraphrased and reorganized from **The Justin Sun
Prize contributors**, awards repository revision
`f6ef7124a8569d2549c2614c6cf64e8da9b32d5e`, with direct links throughout.
Its first-party documentation and records are licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), as described in
[LICENSE-CONTENT](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/LICENSE-CONTENT).
Submission comparisons are our dated summaries of the linked public records;
submitter assertions are distinguished from review outcomes.
