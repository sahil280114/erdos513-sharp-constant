The corrected manuscript and complete Lean 4 formalization of the sharp
maximum-term constant in **Erdős Problem 513 / JSP-000411**.

- **Manuscript:** the attached `main.pdf`, 91 pages, with the full mathematical
  proof, Section 9.2 repair and appendix mapping the arguments to Lean.
- **Formal endpoint:** `Erdos513.sharpMaximumTermTheorem`, proving the exact
  constant, the unique critical parameters in the stated box and attainment.
- **Selected proof version:** `405289feb53fe7f74d7fdd1d3de09a0008deeb7a`.
- **Manuscript version:** `9731b5a69705c3dc9f34ff6f22ca91b32f8de18d`.
- **Toolchain:** Lean 4.34.0 and the pinned Mathlib/dependency manifest.
- **Review submission:** [Justin Sun Prize PR #5641](https://github.com/TheJustinSunPrize/awards/pull/5641).

The completed verification record covers 5,816 local modules and 447,281 project
theorem declarations, with only `propext`, `Classical.choice` and `Quot.sound`.
An optional additional clean project rebuild was stopped before completion; no
successful result is claimed for that attempt.
See the repository's verification and submission records for current results
and limitations. Submission does not establish organizer acceptance or priority.

Original sharp theorem and strategy: **Will Howe, Grant Huffman, Jensen Kohlmeyer
and Liam Kruer**. Reused Lean foundations and interval machinery: **Tejasvi Singh
Tomar**. Corrected exposition and this complete AI-assisted formalization:
**Sahil Chaudhary**. Original authorship, source licenses and actual AI assistance
are detailed in `ATTRIBUTION.md` and preserved in the repository history.

The source archives contain the project and pinned dependency configuration,
without compiled build artifacts. Consult `HANDOVER_NEXT_AGENT.md` for the
certificate-heavy build's resource requirements and reproduction commands.
