# Manuscript brief (shared by all section agents)

Goal: a full new LaTeX manuscript, `manuscript/main.tex`, titled "The sharp constant in the
Erdős maximum-term problem: a corrected and formally verified proof", author Sahil Chaudhary,
for a prize submission accompanying the complete Lean proof in this repository.

## Credit (non-negotiable)
- The theorem, the constant, and the proof strategy are due to Howe, Huffman, Kohlmeyer and
  Kruer, cited as `\cite{HHKK}`. Never present their results or ideas as new. Phrases like
  "Following \cite{HHKK}" / "as in \cite[Section 9]{HHKK}" are expected throughout.
- New in this manuscript: (1) the correction of the Section 9.2 residue classification
  (`correction/CORRECTION.md`, `lean/Erdos513/Correction.lean`); (2) a complete Lean 4
  verification; (3) places where the Lean proof uses a different (verified) argument than the
  paper. Say so explicitly where it happens.

## Sources
- `correction/main_corrected.tex` (the paper with the fix applied; very compressed). The
  original is `references/original/source/main.tex`.
- Lean sources `lean/Erdos513/*.lean` (the verified proof). Stream notes with signatures and
  deviations from the paper: `notes/push_20261125/*.md` (estrf, estte, w2, peakfinal, sprune,
  smodels, s9, sbox, snum, cyc), `notes/continuation_20261125_push.md`, `HANDOVER_NEXT_AGENT.md`,
  older notes in `notes/*.md`.

## Style
- amsart, shared preamble `manuscript/preamble.tex` (theorem, lemma, proposition, corollary,
  definition, remark, `leanremark` environments; macros `\Z \R \C \N \dd`, `\lean{Name}` for
  Lean identifiers). Do not edit `preamble.tex`, `main.tex` or `bibliography.tex`.
  Cite only keys HHKK, EP513, HeTang, ClunieHayman, Tomar, Lean, Mathlib, FC.
- Write the mathematics fully: the paper is terse; expand each step into readable statements
  and proofs (state lemmas, then prove them). Stay faithful: do not invent results or constants.
  Every constant must come from the sources. If unsure, keep the paper's wording and add a
  `% TODO(check): ...` comment.
- At the end of each subsection (or major lemma) add a `\begin{leanremark}...\end{leanremark}`
  naming the Lean declarations and files that check it. Verify each name exists with grep
  (`grep -rn "theorem <name>" lean/Erdos513`). Never cite a name you did not find.
- Labels prefixed by your section file name, e.g. `\label{s07:peak-main}`. You may reference
  other sections only by section name in words (no `\ref` across groups).
- Large computations (tables, certificates): describe what is checked and the counts; do not
  reproduce data.

## Files and builds
- Write only your assigned files in `manuscript/sections/`. Test-compile with a wrapper
  `manuscript/build/test_<group>.tex`:
  ```
  \documentclass[11pt,reqno]{amsart}
  \input{../preamble}
  \begin{document}
  \input{../sections/<file>}
  ...
  \input{../bibliography}
  \end{document}
  ```
  run from `manuscript/build`: `pdflatex -interaction=nonstopmode test_<group>.tex` (twice).
  It must compile with no errors (undefined citations/refs to other groups are fine).
- Do not run git commands that change state. Do not touch any Lean file.
- Final report: files written, page count of your test PDF, list of Lean names cited, and any
  TODO(check) items.

## Revision 2 (owner's instructions, 26 November 2026)
1. Lean remarks are gone from Sections 2-10; the appendix map is the only Lean index. Also
   remove remaining inline `\lean{...}` mentions from the mathematical prose of Sections 2-10
   (Sections 11-12 and the appendices keep theirs).
2. Wherever the verified (Lean) proof differs from the paper, present ONLY the verified
   argument, written out in full mathematical detail exactly as the Lean proof does it.
   Delete the paper's alternative argument. At most one short sentence may say that the
   argument differs from \cite[...]{HHKK}; do not describe the paper's version.
3. Credit: steps that follow the paper keep their `\cite{HHKK}` credit. Steps proved by the
   verified route that differs are NOT credited to HHKK; present them as the argument of this
   work ("we prove", "the following argument"). Do not over-claim either: the theorem, the
   constant, the extremal family and the overall strategy remain credited to HHKK.
4. Keep full detail. Do not shorten proofs. Keep labels used by other files.
5. Use the Lean sources to get the verified argument right; do not invent steps.
6. Recompile your test wrapper (`manuscript/build/test_<group>.tex`) until clean. Report the
   list of places changed.

## Revision 2 completion (26 November 2026)

- Finished the audits and revisions of `s05_plateau`, `s06_duality`, `s09_arith`,
  `s10_spectral`, and `a2_tables`. Removed the remaining Lean mentions from the
  mathematical prose in `s02_problem`; retained the introduction and formal-verification
  sections. All pre-existing labels are preserved.
- The mathematical exposition now uses the exact loss factorizations, relation-free
  `17/16` bound, shift-invariance two-edge argument and homogeneous quintic, explicit
  extra-norm Hessian, Taylor phase enclosures, and recursive split-tree coverage.
- The arithmetic exposition uses the scale-`2^80` refined A covers, the algebraic
  synchronization bound with its larger even tail, and the complete K check with
  `10^-9` strictness allowance. Its disk-leaf extension is proved by the sector cone
  decomposition and radial convexity used in the source.
- The spectral exposition uses ordered-product remainders, the independent uniform
  base cap, 42 spectral boxes, and 5/7/4 weight/window leaves. Stale original-certificate
  counts and margins were replaced. The rigidity-to-uniqueness dependency is explicit.
- Appendix B distinguishes retained source tables from the certificates actually used;
  in particular Table P is not read and the 80-leaf plateau certificate is described.
- Validation: two successful final passes each for test B, test D, and the full document;
  the full document has 90 pages, no errors, no undefined references or citations, and
  no overfull horizontal boxes. Test D has only cross-group reference warnings.
  The existing 1.21-point title/contents vertical-box warning is visually harmless.
  Rendered all pages for overview inspection and inspected key revised displays at
  higher resolution. Independently checked the loss, quartic, quintic, and Hessian
  identities symbolically, and recomputed the spectral-output lower endpoints exactly.
- No Lean source, `main.tex`, `preamble.tex`, or `bibliography.tex` was edited. This
  manuscript validation does not constitute a new build of the Lean development.
- The user's current instruction authorizes a local manuscript commit and explicitly
  forbids pushing; it supersedes the earlier no-git-mutations instruction for this task.
