# Submission preparation

**Current state: not ready. No PR, issue, email or award claim has been sent.**

Target: Erdős 513, catalog JSP-000411.

Official participation instructions:
https://www.hejustinsun.com/prize/participation

Catalog:
https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0401-0500.md#JSP-000411

The rules checked on 24 November 2026 require a complete Lean proof for a
formalization submission; intermediate lemmas and conditional proofs with
missing assumptions are not accepted. A complete mathematical paper does not
make an incomplete formalization eligible. Mathematical attribution may be
registered separately before formalization. The requested combined preparation
is therefore still development work. A passing component build does not change
this status.

For a future valid formalization registration, the submitting account must own
the proof repository. The record needs a full commit SHA, target theorem names
and paths, precise statement mapping, dependency pins, reproducible build and
axiom audit. Original solver attribution and formalizer attribution must remain
distinct. Verification, public review and award confirmation are separate from
submission. Current catalog status is Open / Lean proof No / Eligible to claim No.

## Prepared

- Unchanged original paper and source, with author/version/license provenance.
- Separate correction note, concrete counterexample and source patch.
- Exact audit programs and records, including qualified numerical differences.
- Pinned Lean project and true component proofs.
- Explicit full target proposition, without a placeholder theorem.
- Attribution statement distinguishing source mathematics, reused code and new work.

## Still required

- Discharge the remaining substantive mathematical formalization stages listed
  in `notes/analytic_dependency_map.md`, then assemble the actual target theorem.
- Rebuild that full theorem from the pinned dependency state and inspect its
  kernel axioms. `sorryAx`, added assumptions and native evaluation axioms are
  not an acceptable substitute for the proof.
- Record the actual formalizer identity, an owned public proof repository and
  the verified full commit SHA. No identity or repository has been invented.
- Recheck the current public submission history before registration. An earlier
  unsuccessful public search is not a guarantee about other contributors.

The user has already authorized preparing and eventually submitting the complete,
properly attributed result. This document does not request another permission
step; it records the evidence still needed to make that submission truthful.
