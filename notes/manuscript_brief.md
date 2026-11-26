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
