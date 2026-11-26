# Prepublication repository scrub

Checked 26 November 2026 against branch `continuation/upper-bound` at
`9731b5a69705c3dc9f34ff6f22ca91b32f8de18d`. Report-only inspection: no files
were removed, licenses changed, credentials rotated, commits made, history
rewritten or remote operations performed by this audit.

**Result:** no credential leak or repository-size blocker was detected in the
checked publication history. Preserve the attribution records, publish the
intended branch explicitly, and review the final staged changes separately.
This is a pattern-based publication check, not a guarantee that all sensitive
information has been recognized.

## Scope and method

The `repo-scrub` skill was read and its report-only script executed with
`python3 -u`. It reported zero tracked credential-pattern findings, no tracked
`.env` files, no history keyword hits and an existing license. No automatic fix
mode was used.

The skill excludes files larger than 1,000,000 bytes and uses a limited set of
secret patterns. A supplementary read-only scan therefore examined every blob
reachable through the local refs, including the 17 blobs over that size limit.
It checked private-key markers, AWS access IDs, GitHub/Google/Slack/OpenAI token
formats, credential assignments and authorization headers. It also searched for
IPv4 addresses, cloud hostnames, home-directory paths and email domains without
printing credential or private contact values. Matches were manually classified.

The scan covered 6,524 blobs, approximately 241 MiB uncompressed. This includes
Codex snapshot tree refs as well as the publication branch. The publication
branch's 13 commits contain 6,502 distinct blobs, totaling 252,679,130 uncompressed
bytes. The checkout has 6,477 tracked files. The largest historical blob is
`lean/Erdos513/Certificates/SurrogateRootRows.lean`, 5,830,771 bytes. No blob
exceeds 100 MiB. The only current tracked binary deliverables are the manuscript
and original-paper PDFs; publication-branch history contains no compiled shared
libraries, Lean object files or source archives.

## Findings

- **Credentials:** zero candidate credential-pattern matches in the extended
  scan. No private-key or environment configuration file was found in the
  publication history. `scripts/remote/vm.env` exists locally, is ignored and
  has never been tracked in the inspected history. Its contents were not printed.
- **Host details:** no cloud hostname was found. The sole IPv4-shaped match was
  a nested Lean field projection in `ThetaNewtonAnalytic.lean`, not an address.
  Documentation and logs contain the owner's local project path and the standard
  VM account home directory. These are reproducibility context, not credentials.
  The documented `VM_HOST` and `VM_KEY` values are illustrative placeholders.
- **Contacts:** source texts contain the original authors' public institutional
  contacts; submission research contains the published prize contact. These are
  attribution/procedure references. Git author metadata also retains the owner's
  configured email address; preserve the original authorship history rather than
  presenting a rewritten history as original.
- **Authorship:** the inspected commits comprise nine attributed to
  `sahil280114` and four attributed to `Codex` at the `local.invalid` domain.
  The skill's bot heuristic did not flag Codex, so this was checked manually.
  Public contribution documentation should connect Sahil Chaudhary's GitHub
  account to the work and explain actual AI assistance. The historical bot
  identity must not be silently represented as an independent human verifier.
- **Licenses and provenance:** the full Apache 2.0 license exists at the root and
  in `LICENSES/Apache-2.0.txt`. `ATTRIBUTION.md` distinguishes new code, Tomar's
  reused foundations, and the HHKK source under CC BY 4.0. Original-source,
  Tomar-source and interval-source manifests are tracked. The corrected original
  TeX carries an explicit derivative notice and retains original authorship;
  the new manuscript retains its mathematical antecedents. No license replacement
  is indicated by this inspection.

## Publication handling

Local `refs/codex/turn-diffs/*` refs point to snapshot trees and include 22 blobs
outside the publication branch history, among them untracked working material.
**Push the intended branch explicitly. Do not use `git push --mirror`.** Normal
branch publication does not need these internal snapshot refs.

Leave the following local items out of the submission commit unless separately
reviewed and intentionally selected:

- `scripts/remote/vm.env` and ignored dependency/build directories;
- `audit/certificates/directed_quadrature_kernel.so`;
- the two untracked `SurrogateD*order6up_00009.lean` prototypes;
- unrelated untracked research and working notes.

Stage selected publication files rather than running an indiscriminate `git add
-A`. Optional ignore additions for accidental-staging protection are `.env`,
`.env.*` (with an exception for intended examples), and
`audit/certificates/*.so`. The existing explicit VM-config ignore already
protects the known connection file. No ignore edits were made by this audit.

Final publication commits created after the checked revision require a check of
their added/changed content. No secret rotation or history rewrite is warranted
by the findings above.
