# Submission preparation

Updated 26 November 2026. **The full sharp Lean target is proved and the contribution is submitted
for organizer review in [PR #5641](https://github.com/TheJustinSunPrize/awards/pull/5641).**
The PR opened on 26 November 2026 at 14:37:21 UTC. This supersedes the earlier
incomplete-proof and preparation status. No organizer acceptance or award is claimed.
Public actions and their URLs are recorded in `record.json` when they occur.

Problem: **Erdős 513 / JSP-000411**. Applicant: **Sahil Chaudhary**, GitHub
[`sahil280114`](https://github.com/sahil280114), with the AI-assisted contribution
and reused sources described in `../ATTRIBUTION.md`.

## Completed proof and manuscript

- Full theorem: `Erdos513.sharpMaximumTermTheorem`,
  `lean/Erdos513/SharpMaximumTerm.lean`; statement:
  `Erdos513.Target.SharpMaximumTermTheorem`, `lean/Erdos513/Target.lean`.
- Completed proof commit: `405289feb53fe7f74d7fdd1d3de09a0008deeb7a`, on
  `continuation/upper-bound`. The theorem has no mathematical hypotheses.
- Saved successful verification: `notes/build_verification.json`, generated
  26 November 2026 at 12:18:31 UTC. It records 5,816 local modules,
  447,281 project theorem declarations and only the axioms `propext`,
  `Classical.choice`, `Quot.sound`. This was an incremental build, not a new
  cold build on a second machine. Any later reproduction must have its own record.
- Manuscript: `manuscript/main.pdf`, 91 pages; exact statement is Theorem 2.7
  (printed p.7). The audit repairs and PDF are at
  `9731b5a69705c3dc9f34ff6f22ca91b32f8de18d`.
- Mathematical source: Howe–Huffman–Kohlmeyer–Kruer, Hexagon 2611.00583v1,
  Theorem 1.1, with the separately identified Section 9.2 correction. The
  original source and attribution are retained; no author endorsement is claimed.
- Statement correspondence: `notes/statement_mapping.md` and the source review
  in `notes/submission_statement_review_20261126.md`. The target directly uses
  the original entire-function supremum of the bounded-ratio limit inferior.

## Current submission and verification status

JSP-000411 is outside the inspected MathDB pilot. Follow the
[current contribution instructions](https://github.com/TheJustinSunPrize/awards/blob/main/CONTRIBUTING.md)
and [PR template](https://github.com/TheJustinSunPrize/awards/blob/main/.github/PULL_REQUEST_TEMPLATE.md).
The full manuscript and Lean evidence can be supplied together; mathematical
review is required, but the original authors need not first register a claim.

Completed:

- Published the original repository at
  [sahil280114/erdos513-sharp-constant](https://github.com/sahil280114/erdos513-sharp-constant),
  preserving licenses, attribution and branch history after a full-history
  credential-pattern and publication review.
- Checked all 13 distinct pinned public file links in the submission through the
  GitHub API; `publication_evidence.json` records their paths and object hashes.
- Submitted a catalog-only PR changing exactly the four permitted fields for
  JSP-000411. The original problem description and eligibility fields are unchanged.
- Supplied the complete corrected manuscript, proposed statement correspondence,
  exact proof SHA, dependency pins, build commands, historical transitive axiom
  evidence and documented AI assistance.
- Disclosed competing [PR #5640](https://github.com/TheJustinSunPrize/awards/pull/5640),
  including its overlapping Section 9.2 correction. No earlier public completion
  date or formalization priority is claimed for our proof.

An additional clean project rebuild is running in a new directory on the
existing build VM, reusing only pinned library dependencies. Its result will
be recorded separately from the completed historical incremental verification.
No fresh pass, independent human review or separate checker implementation is
claimed until supported by its actual record. The Formal Conjectures adapter
remains unproved and is not part of this submission's claim.

The PR contains catalog references only; proof source, archives, binaries
and dependency files stay in the external original repository. Maintainers
manage the index, eligibility, candidate register and award decisions.

## Attribution and later claim

The mathematical theorem, constant, extremal family and overall strategy retain
their original attribution. Sahil's contribution is completion of this
AI-assisted formalization, the documented Section 9.2 correction, the alternative
verified arguments and the exposition. Imported Tomar analysis and interval
machinery remain credited and licensed. Any additional mathematical-solver
recognition is requested for the specified contribution, not presumed to replace
the original authors' credit.

After the contribution PR merges, the applicant uses the personal claim form
and completes the required identity email. A role's 14-day review starts when
maintainers publish its candidate notice. Submission, successful verification,
merge and a completed review period are distinct from an award. The
[submission playbook](../notes/justin_sun_submission_playbook_20261126.md)
records the detailed procedure and comparisons with previous submissions.
