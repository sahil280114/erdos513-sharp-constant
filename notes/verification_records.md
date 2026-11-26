# Verification records

The full target is proved by `Erdos513.sharpMaximumTermTheorem`. This index
distinguishes the completed verification run from preserved earlier records.

## Completed run

- [`build_verification.json`](build_verification.json): generated at
  `2026-11-26T12:18:31.313272+00:00`; 5,816 local imported modules,
  447,281 audited theorem declarations, `full_sharp_target_proved: true`.
  It records a SHA-256 digest for every local module in the aggregate import closure.
- [`push_20261125/verify_milestone4.log`](push_20261125/verify_milestone4.log):
  successful build and final verifier transcript for that completed run.
- [`continuation_axioms.txt`](continuation_axioms.txt): final theorem axiom output;
  the allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`.
- [`../HANDOVER_NEXT_AGENT.md`](../HANDOVER_NEXT_AGENT.md): current proof map,
  build requirements and reproduction instructions.

## Earlier records, retained as provenance

- [`../logs/project_axioms.log`](../logs/project_axioms.log) and
  [`project_axioms.txt`](project_axioms.txt) describe earlier incomplete runs.
  Their counts and incomplete-target messages do not describe the completed proof.
- The sections explicitly marked historical in [`../HANDOFF.md`](../HANDOFF.md),
  [`formal_status.md`](formal_status.md), and [`../README.md`](../README.md)
  retain earlier open obligations. The current handover supersedes them.

Raw logs have been preserved without editing. A fresh invocation of
`python3 -u scripts/verify_project.py` writes new logs and a new verification
record; archive the existing evidence first if it needs to be retained.

## Manuscript review

[`manuscript_final_audit_20261126.md`](manuscript_final_audit_20261126.md)
reviews the pre-repair manuscript at `5816810` and records the findings.
[`manuscript_final_reaudit_20261126.md`](manuscript_final_reaudit_20261126.md)
records their resolution and the rebuilt PDF checks. These manuscript reviews
compare the current sources with the completed build record; neither is a fresh
full Lean compilation on a second machine.
