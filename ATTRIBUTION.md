# Attribution and provenance

## Original mathematical solution

The original proof and theorem are attributed to **Will Howe, Grant Huffman,
Jensen Kohlmeyer and Liam Kruer**, the authors of *The sharp constant in the
Erdős maximum-term problem*, Hexagon 2611.00583v1. The paper is dated 17 November 2026
and was posted 18 November 2026. Its record states CC BY 4.0 and discloses AI
assistance. Preserve its author names, source link, version and license when
sharing either the original or a corrected copy.

- Record: https://hexagonmath.org/2611.00583v1
- PDF: https://hexagonmath.org/pdf/2611.00583v1
- Source: https://hexagonmath.org/src/2611.00583v1
- License: https://creativecommons.org/licenses/by/4.0/

The original paper, TeX and tables in `references/original/` are unchanged.
The SHA256 of `main.tex` is
`65f69f0830ba826306858504f0871579be3af2a21347020a9ba3ca438e6e358b`.
`correction/main_corrected.tex` is explicitly marked as a derivative containing
the Section 9.2 correction. It does not imply that the original authors approved
that correction or a prize submission.

The He–Tang family and its Clunie–Hayman predecessor retain the citations given
in the original paper. This project does not claim to have invented the
extremizing family or the sharp theorem.

## Local correction and independent validation

The Section 9.2 correction, audit programs, explanatory notes and new Lean modules
were developed in this user-requested AI-assisted workspace with ChatGPT and
parallel agents. Their contribution is the correction of one residue-pattern
classification, independent validation of the paper, and new formalization work.

This contribution must be described separately from the original solution.
The formalization also supplies alternative proofs of two parameter-system
steps: a certified quantitative Newton/Banach argument for existence, and a
deduction of uniqueness from the source's local periodic rigidity together
with the verified angular shape. These are new proof-development choices,
while the critical equations, constants and sharp-value claim remain attributed
to the original authors.
Neither finding the paper nor replaying its certificates establishes authorship
of its theorem. No external recognition, author endorsement, priority ruling or
prize entitlement is asserted here.

**Human contributor and repository maintainer:** Sahil Chaudhary,
GitHub [`sahil280114`](https://github.com/sahil280114). This formalization and
manuscript were developed under his direction with the AI assistance described
here and in the preserved commit history. The authenticated GitHub account
identifies Sahil Chaudhary; this account connection is not an organizer's identity
verification or a ruling on award credit. Commits attributed to Codex or other
AI tooling record that assistance, and their original attribution is preserved.
The original public repository is
[`sahil280114/erdos513-sharp-constant`](https://github.com/sahil280114/erdos513-sharp-constant).

## Reused Lean analysis

Eight derived modules under `lean/Erdos513/Tomar/` come from **Tejasvi Singh
Tomar**, `tejasvi/maximum-term-bound`, tag `v4`, commit
`2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1`.

- Repository: https://github.com/tejasvi/maximum-term-bound
- Mathematical paper: https://doi.org/10.5281/zenodo.23716682
- Certificates, code and Lean proof: https://doi.org/10.5281/zenodo.23716683
- License: Apache License 2.0, preserved in `LICENSES/Apache-2.0.txt`.
- Original citation metadata: `references/tomar/CITATION.cff`.

The imported files retain their mathematical declarations and proofs. Local
changes are attribution headers and replacement of import paths with the project
prefix. Exact original and local hashes are in `notes/tomar_source_manifest.json`.
The upstream namespace remains `Mt51a`. Unproved upstream hypothesis definitions
are not presented as proved sharp bounds.

Four additional interval modules under `lean/Erdos513/Certificates/` are derived
from the same repository's `Mt51aCert/Arith`, `Mt51aCert/Encl`,
`Mt51a/Cert/Basic` and `Mt51a/Cert/EnclSound`. These retain the mathematical proof
content while narrowing imports and changing the namespace. One midpoint
definition is extracted from `Mt51aCert/KTree`. The detailed changes and hashes
are in `notes/interval_source_manifest.json`. New reciprocal, square-root,
expression and shared-expression checker proofs are identified separately.

The maximal-lifespan endpoint argument in `ExposedSequence.lean` also adapts
Tomar's proof of `exists_event`, with an explicit attribution header. Its new
consecutive-sequence construction must not erase that source credit.

The new Lean sources and independent checker code are supplied under Apache 2.0.
Text or data reproduced or adapted from the original manuscript retain their
CC BY 4.0 attribution and license. Mathlib and Lean are separately licensed
dependencies with their pinned revisions recorded in the project.

## Prize roles

Any future report of the mathematical solution must name the four original
authors and attach the correction separately. Any future formalization claim
must distinguish the new Lean proofs from the imported Tomar infrastructure and
identify the actual formalizer and repository owner. Whether the local correction
qualifies for any additional mathematical credit is for the organizers to decide.

As of 26 November 2026 the package contains a complete, kernel-checked
formalization of the target statement (`Erdos513.sharpMaximumTermTheorem`). It has
been submitted for review in
[Justin Sun Prize PR #5641](https://github.com/TheJustinSunPrize/awards/pull/5641)
on 26 November 2026. This is not an organizer verification, award claim or
priority ruling.

The 25-26 November 2026 continuation that completed the formalization (commits
from `4da8322` on) was prepared with Claude (Anthropic) and parallel agents under
the repository owner's direction. It is formalization work; the mathematics
remains attributed to the original authors.

The Section 6 formalization derives the source's Schur inequalities through
exact Toeplitz multiplier determinants. The extra two-component surrogate
norm uses a direct positive-polynomial Hessian proof. These are new proof
choices in the AI-assisted formalization; the inequalities, formulas and their
role in the sharp-constant argument remain attributed to the original authors.
The finite-run limit and radial-profile formalizations likewise retain the
source's mathematical attribution, including the stated virtual-radius slack.
