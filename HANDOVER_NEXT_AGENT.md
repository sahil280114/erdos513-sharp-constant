# Erdős 513: handover for the next person

Written 26 November 2026 (Europe/Amsterdam) at the repository owner's request, for
a mathematician, Lean developer or AI agent taking over. It replaces the
25 November handover; that text is in git history
(`git show 4bc5fa5:HANDOVER_NEXT_AGENT.md`). The original handoff, with the
mathematical background, is `HANDOFF.md`.

## 1. Status

**The full target is proved in Lean, with no hypotheses:**

```lean
-- lean/Erdos513/SharpMaximumTerm.lean
theorem Erdos513.sharpMaximumTermTheorem : Erdos513.Target.SharpMaximumTermTheorem
```

- `scripts/verify_project.py` passed on the build machine on 26 November 2026:
  **5,816 local modules and 447,281 theorem declarations**, every one
  depending only on `propext`, `Classical.choice` and `Quot.sound`.
  `notes/build_verification.json` records `full_sharp_target_proved: true`; §5 says
  exactly when the verifier sets that flag.
- Committed on branch `continuation/upper-bound`
  (`git log -1 -- lean/Erdos513/SharpMaximumTerm.lean` shows the commit).
  Published, with the owner's authorization, at
  [sahil280114/erdos513-sharp-constant](https://github.com/sahil280114/erdos513-sharp-constant).
  [Prize PR #5641](https://github.com/TheJustinSunPrize/awards/pull/5641) submits
  the manuscript and proof for review. See `submission/record.json` for current
  publication, verification and claim status. No organizer acceptance is claimed.
- Not done yet (details in §8): an independent from-scratch rebuild on a second
  machine; a human review of the statement against Theorem 1.1 of the paper; the
  separate Formal Conjectures statement adapter (`notes/statement_mapping.md`).

## 2. Ground rules of this project

- No `sorry`, `admit`, new `axiom`, `native_decide` or kernel bypass. Finite
  computations are checked with `decide +kernel`. The verifier enforces all of this.
- Keep attribution (§9). Every new Lean file names the original authors, the reused
  Lean foundations, and says "Prepared with AI assistance."
- Commit only verified milestones: module rebuilt, `scripts/verify_project.py` and
  the axiom audit passed. Never push, publish or submit without the owner's
  explicit instruction.
- Python scripts use the standard library only, run with `python3 -u`, and log
  verbosely and unbuffered.
- Never commit machine credentials; `scripts/remote/vm.env` is gitignored for this.
- Do not try the full build on a small laptop (§6).

## 3. The statement

`lean/Erdos513/Target.lean`:

```lean
def SharpMaximumTermTheorem : Prop :=
  ∃ q t y : ℝ,
    parameterBox q t y ∧ criticalEquations q t y ∧
    (∀ q' t' y' : ℝ, parameterBox q' t' y' → criticalEquations q' t' y' →
      q' = q ∧ t' = t ∧ y' = y) ∧
    (170917142 / 100000000 : ℝ) < Theta.activeNorm q t ∧
    Theta.activeNorm q t < (170917143 / 100000000 : ℝ) ∧
    Mt51a.B = (Theta.activeNorm q t)⁻¹ ∧
    Mt51a.IsTranscendentalEntire (Theta.entire q t) ∧
    liminf (fun r : ℝ =>
      Mt51a.maxTerm (Theta.entire q t) r / Mt51a.maxModulus (Theta.entire q t) r)
      atTop = (Theta.activeNorm q t)⁻¹
```

In words: the critical theta parameters exist and are unique in the box; the active
norm `A` satisfies `1.70917142 < A < 1.70917143`; the Erdős constant
`B = sup_f liminf μ(r,f)/M(r,f)` over transcendental entire `f` equals `1/A`; and
the theta function attains it. Source: Will Howe, Grant Huffman, Jensen Kohlmeyer,
Liam Kruer, *The sharp constant in the Erdős maximum-term problem*, Hexagon
2611.00583v1, Theorem 1.1. Corrected TeX: `correction/main_corrected.tex`.

`Target.lean` and every other Lean file of the supplied checkpoint `7bbc1c3` are
unchanged except three: the aggregate import list `lean/Erdos513.lean`, the audit
`lean/Erdos513/AxiomAudit.lean` (final-theorem check, §5) and logging in
`lean/run_lake.py`. Everything else was added. Check:

```bash
git diff --name-status --diff-filter=MDR 7bbc1c3 -- lean
```

## 4. Proof map

```
sharpMaximumTermTheorem                          SharpMaximumTerm.lean
└─ FinalAssembly.sharp_of_peakExclusion          FinalAssemblyDrop.lean
   ├─ FinalAssembly.sharp_of_exclusions          FinalAssembly.lean, FinalAssemblyCore.lean
   │    universal upper bound lowerRatio_le_inv_activeNorm from: ThetaRoot (critical
   │    triple, norm enclosure, attaining function), StrictCapKnots, the gap reduction
   │    MixedGapReductionVerified with MixedArithmeticComparison (Branch C), and
   │    ArithmeticLocalizationK.bilateral_cap_ge (Branch A, Section 11)
   ├─ dropExclusion            Section 10         DropExclusionProof.lean
   ├─ riseFlatExclusion        by reversal        FinalAssemblyDrop.lean, LocalKnotsReversal*.lean
   └─ peakExclusion            Section 9          SharpMaximumTerm.lean
        └─ peakExclusion_of hrf hte hW            PeakExclusionProof.lean
             ├─ CyclicRelationFree.relationFreeEstimate   Sec. 8.1, tex line 388
             ├─ CyclicTwoEdge.twoEdgeEstimate            Sec. 8.1, tex lines 397-405
             └─ PeakWeighted.weightedTailBound           Sec. 9.1, tex lines 465-497
```

The three local exclusions are statements about three consecutive tied knots
(`LocalKnots.lean`: `PeakExclusion`, `DropExclusion`, `RiseFlatExclusion`).

**Section 10** (`DropCover.lean`, `DropModel*.lean`): for every capped equal-gap
drop configuration the Table D model margin is nonpositive (Fourier duality with
attenuation, gauge, conjugation). 8,497 kernel-checked corner certificates
(`Certificates/SurrogateDNat_*`, 1,063 modules), box interpolation for 5,247 boxes
(`SurrogateBox.boxCheck_sound8`, `Certificates/SurrogateDBox_*`), 559 prune boxes
(`DropPrune*.lean`), and one recursive cover of the unit cube per model
(`Certificates/SurrogateDCover_*`).

**Section 9** (`PeakCover*.lean`, `PeakModel*.lean`): nine Table S model
inequalities; 20,081 corner certificates (`Certificates/SurrogateSNat_*`, 704
modules; `Certificates/SurrogateS9Nat_*`, 1,809 modules for the ninth model with
real exponents); box interpolation (`Three.boxCheck_sound4`, `Two.boxCheck_sound8`,
`SurrogateSBox9.boxCheck_sound16`) for 2,289 boxes (`Certificates/SurrogateSBoxes_*`);
509 prune boxes (`PeakPrune*.lean`); 225 reflection boxes removed by finite
reversal; nine covers with 3,014 split nodes (`Certificates/SurrogateSCover_*`).
The non-coincident case is classified by `ResidueClassGap.gap_classification`,
which uses the two Section 8.1 estimates. The weighted tail bound gives the four
weighted boxes of the ninth table and the bootstrap `u ≥ 1/46`
(`PeakWeightedBootstrap.lean`). Radial two-point bounds are in `PeakRadial*.lean`.

**Numerics core**: `SurrogateKronecker.lean` (Kronecker packing),
`SurrogateNatBounds.lean`, `SurrogateSNatBounds.lean`,
`Certificates/SurrogateRootRows.lean`, `Certificates/RationalBoxCover.lean`.

## 5. What has to be trusted, and how it is checked

- **Trusted:** the Lean 4.34.0 kernel; Mathlib at the pinned commit; the statement
  above and the definitions it uses (unchanged since the supplied checkpoint, §3).
- **Untrusted and harmless:** every Python generator and every data manifest. They
  only propose certificates; the kernel re-checks each one with `decide +kernel`. A
  generator bug can make the build fail, not prove something false.
- `scripts/verify_project.py` checks the paper sources against
  `references/original/source_manifest.json` (two copies). It scans every imported
  module for `sorry`, `admit`, `axiom`, `native_decide` and `debug.skipKernelTC`. It
  checks the Lean version, the Mathlib revision and the nine dependency checkouts,
  runs `lake build`, then runs `Erdos513/AxiomAudit.lean`. That audit requires
  every theorem in the namespaces `Erdos513.` and `Mt51a.` to use only the three
  standard axioms and finds no project `axiom` declarations. Finally the verifier
  confirms that no imported source changed during the run.
- `full_sharp_target_proved` is `true` only if the audit finds a theorem named
  `Erdos513.sharpMaximumTermTheorem` whose type is exactly the constant
  `Erdos513.Target.SharpMaximumTermTheorem` and whose axioms are the standard three.
  This check was added on 26 November; before that the flag was hard-coded `false`.
- `notes/continuation_axioms.txt` has `#print axioms` for the main endpoints
  (`lean/Erdos513/ContinuationAxioms.lean`).
- Stream notes in `notes/push_20261125/` are working notes, not evidence. The
  kernel build is the evidence.

## 6. Build and verify from scratch

**Machine.** Recommended: 32 or more cores, at least 128 GB RAM, at least 100 GB free
disk. Build output is about 46 GB. A corner-certificate module takes about 5 s and
about 4.6 GB of RAM, so cap parallelism by memory (`LEAN_NUM_THREADS=24` on a
123 GiB machine). Measured on an AWS m7a.8xlarge (32 vCPU, 123 GiB, Ubuntu 24.04):
the Table S corner certificates took 24 min, the ninth-model corners 57 min, and
the rest of the project as of 25 November 19 min. The Table D corners take a
similar time per module. Expect 2 to 3 hours in all, with Mathlib from its cache.

**Commands**, from the repository root of a fresh clone, with `elan` installed:

```bash
cd lean
lake exe cache get
LEAN_NUM_THREADS=24 python3 -u run_lake.py build
cd ..
python3 -u scripts/verify_project.py
cd lean
python3 -u run_lake.py env lean Erdos513/ContinuationAxioms.lean
```

Success looks like this: the verifier ends with `Verified N local modules and M
theorem declarations.` and `The full sharp target is proved:
Erdos513.sharpMaximumTermTheorem.`, and the last command prints
`'Erdos513.sharpMaximumTermTheorem' depends on axioms: [propext, Classical.choice,
Quot.sound]`.

**Building on a rented machine from a laptop** (how this push worked):
`scripts/remote/` has `bootstrap_vm.sh` (prepare a fresh Ubuntu machine),
`push` (rsync the sources; excludes `.git`, `lean/.lake`, logs and `vm.env`),
`build <Module ...>` (push, build, print errors and `[remote] exit=N log=...`),
`vm '<command>'` and `pull <remote path> <local path>`. Create the gitignored file
`scripts/remote/vm.env` with two lines, `VM_HOST=user@address` and
`VM_KEY=/path/to/private-key.pem`. Run long jobs in `tmux` on the machine.

## 7. Repository map

- `lean/Erdos513.lean`: aggregate; everything it imports is verified.
- `lean/Erdos513/`: hand-written modules; `lean/Erdos513/Certificates/`: generated
  certificate modules. Modules named `*Axioms.lean` are `#print axioms` reports
  outside the aggregate.
- `scripts/certificates/`: certificate generators. Table D: `generate_d_corners_nat.py`,
  `generate_root_rows.py`, `generate_d_cover.py`. Table S: `generate_s_corners_nat.py`,
  `generate_s9_corners.py`, `generate_s_cover.py` (`--nine` for the ninth model),
  `PeakPrune_generate.py`. Their outputs are committed; regenerate only if a table
  or a certificate format changes.
- `data/`: generator manifests (`d_corners`, `d_prunes`, `s_corners`, `s9_corners`,
  `s_prunes`, `arithmetic_k`, ...).
- `references/original/`: the paper's sources and tables (`source/anc/*.json`).
- `correction/main_corrected.tex`: corrected paper (Section 9.2 correction).
- `manuscript/main.pdf`: rebuilt 91-page exposition after the manuscript audit repairs.
  `notes/manuscript_final_reaudit_20261126.md` records the resolved findings and
  checks; `notes/verification_records.md` indexes the completed and historical runs.
- `audit/`: independent exact-arithmetic audit in Python (not used by Lean).
- `notes/continuation_20261125_push.md`: timeline of the 25-26 November push, with
  milestones. `notes/push_20261125/`: briefs and per-stream notes with every
  signature. `notes/build_verification.json`: latest verifier record.

## 8. What is left

1. **Independent reproduction.** All verification so far ran on one machine with
   incremental builds. A from-scratch build on a second machine (§6) is the most
   valuable next check.
2. **Statement review.** `Target.lean` comes from the supplied checkpoint and was
   not changed. A mathematician should still compare it with Theorem 1.1, including
   the definitions of `Mt51a.B`, `Mt51a.maxTerm`, `Mt51a.maxModulus` and
   `Mt51a.IsTranscendentalEntire`.
3. **Formal Conjectures adapter.** Stating the result in the Formal Conjectures
   library's own terms needs a separate, unproved adapter; see
   `notes/statement_mapping.md`. Do not substitute a different transcendence
   predicate or limit expression.
4. **Submission packaging.** The manuscript audit repairs and PDF re-audit are
   complete; see `notes/manuscript_final_reaudit_20261126.md`. Historical sections
   of `README.md`, `HANDOFF.md`, and `notes/formal_status.md` are explicitly
   marked as superseded. Use `notes/verification_records.md` to select the
   completed verification evidence when preparing a submission package.
5. **Housekeeping.** Two unverified, unimported prototypes can be deleted:
   `lean/Erdos513/Certificates/SurrogateDFast_order6up_00009.lean` and
   `SurrogateDVertex_order6up_00009.lean`. `audit/certificates/directed_quadrature_kernel.so`
   is an untracked compiled helper. Harmless linter warnings remain: an unused simp
   argument at `CyclicTwoEdgeOrderTwo.lean:27`, and an unused `hp` in some cover nodes.
6. **Prize follow-up:** publication and contribution PR #5641 were authorized
   and completed on 26 November. The personal claim and identity-email stage
   follows the contribution PR's merge. Historical verification records retain
   their original pre-submission flags; `submission/record.json` records current
   submission status.

## 9. Attribution

Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer
(Hexagon 2611.00583v1, CC BY 4.0). Reused Lean foundations and interval machinery:
Tejasvi Singh Tomar (Apache-2.0). Earlier AI-assisted work in this repository is
described in `ATTRIBUTION.md`. The 25-26 November continuation (commits from
`4da8322` on) was prepared with Claude (Anthropic) under the owner's direction.
It is formalization work, not a claim to the original solution.

## 10. History of the continuation

| Commit | Time (CET) | Content |
| --- | --- | --- |
| `7bbc1c3` | 25 Nov 13:20 | supplied checkpoint |
| `2291799` to `cf5c5ff` | 25 Nov 14:04-16:35 | A5-A11 and K localization, bilateral comparison (Branch A) |
| `4da8322` | 25 Nov 20:46 | arithmetic comparison (Branch C); target reduced to the local exclusions |
| `8ec0c8e` | 26 Nov 02:29 | Section 10 drop exclusion |
| `4bc5fa5` | 26 Nov 12:34 | Section 9 assembled; two analytic statements open |
| latest | 26 Nov | two-edge estimate, weighted tail bound, final theorem |

## 11. Practical notes

- **Kernel cost.** Corner certificates use natural numbers and Kronecker packing: one
  base-2^128 product per sample dot product (`SurrogateKronecker.lean`; 15.6 s down
  to 0.47 s per knot). Inside kernel evaluation avoid `Nat.sqrt` and `Nat.log2`; use
  `SurrogateNatBounds.sqrtFast` (nine unrolled Newton steps) and `expSearch`. Share
  big literal tables and prove them equal to their definition once
  (`Certificates/SurrogateRootRows.lean`, `rows_ok`).
- **Covers.** Every Table D and Table S box set is a recursive binary (guillotine)
  partition of the parameter cube. Each split node is one theorem checked by
  `RationalBoxCover.subsetCheck` (`DropCover.excluded_split`, `PeakCover.split`).
  The tree is found by `build_tree` in the cover generators.
- A Table S box names its raw row by `id`, not by list position.
- The ninth-model bound `b ≤ 199/200` needs the cap `C_0 = 85459/50000`, not
  `C_1 = 171/100`.
- Lean details: `Complex.ofReal` powers often need `simp only` with explicit cast
  lemmas; `Rat.cast_ite` does not exist (use `apply_ite`); `Fin` literal vectors
  often need `norm_num`; do semantic rewriting before unfolding a definition; Bool
  `if` may need `Bool.false_eq_true`/`ite_false`.
- **Parallel AI agents** (used for this push): give each agent a file-name prefix it
  owns, a short brief (`notes/push_20261125/briefs/`) and a notes file it updates
  after every module that builds (`notes/push_20261125/<stream>.md`). Those notes
  made resuming after usage-limit stops cheap. Several agents at once use up a
  plan's usage window quickly.
