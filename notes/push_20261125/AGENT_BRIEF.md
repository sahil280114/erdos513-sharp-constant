# Erdős 513 Lean push — common brief for every parallel stream

Started 2026-11-25 19:21 CET. Hard deadline 2026-11-26 19:21 CET. Read this
whole file before your own task.

## What the project is

A Lean 4 / Mathlib formalization of the sharp constant in the Erdős
maximum-term problem (Howe, Huffman, Kohlmeyer, Kruer, Hexagon 2611.00583v1).
The corrected paper is `correction/main_corrected.tex`. The target proposition
is `Erdos513.Target.SharpMaximumTermTheorem` (`lean/Erdos513/Target.lean`).
Everything except three local gap exclusions is proved or being closed:

- `NoLatePeak`      (paper Section 9, Theorem `thm:peak`, tex lines 447-549)
- `NoLateFlatDrop`  (paper Section 10, Theorem `thm:drop`, tex lines 551-588)
- `NoLateRiseFlat`  (the reversal of the drop theorem; tex lines 201-216)

Section 8 (tex lines 342-445) is the shared machinery: three-knot Fourier
duality, cyclic mean estimates, directed quadrature, interpolation.
Status docs: `HANDOVER_NEXT_AGENT.md` (latest), `HANDOFF.md`.
Constants: `C_0 = 85459/50000` (`PlateauDeletion.originalCap` and literal
`85459/50000` in several files), `C_1 = 171/100`.

## Non-negotiable proof rules

- No `sorry`, `admit`, new `axiom`, `native_decide`, `unsafe`, `implemented_by`,
  or kernel bypass. `decide +kernel` is allowed for concrete finite checks.
- Never weaken a deliverable statement silently. If the paper's statement
  needs a change, or you cannot prove something, say so explicitly in your
  notes file and final report. An honest gap is fine; a hidden one is not.
- A theorem that still needs an unproved fact must take it as an explicit
  named hypothesis, clearly documented. Do not hide it.

## File ownership (several agents share this checkout)

- Create only files whose names start with one of YOUR prefixes (given in your
  task). Never edit, move or delete any other file. Existing verified files
  are read-only for everyone. If you need a change in a file you do not own,
  work around it in your own files or ask the coordinator (SendMessage to
  `main`), then continue with other work while waiting.
- Do not run any `git` command that changes state (no add, commit, checkout,
  stash, reset, clean, worktree). Read-only git is fine.
- Do not create files outside `lean/Erdos513/` and `notes/push_20261125/`
  except generator scripts under `scripts/certificates/` with your prefix.

## Building — the Mac has NO usable Lean build

All compilation happens on a 32-core Linux VM. From the repository root
(`/Users/sahilchaudhary/Downloads/erdos513_original_correction_lean`):

    scripts/remote/build Erdos513.YourModule            # push sources, build, print errors
    ERDOS_FULL_LOG=1 scripts/remote/build Erdos513.X    # same, full log (warnings too)
    scripts/remote/vm 'some shell command'              # run a command on the VM

- Never run `lake` or `lean` on the Mac. Its disk is nearly full.
- The build wrapper prints only error blocks plus a final
  `[remote] exit=N log=... lines=...` line. `exit=0` means the module compiled
  and was kernel-checked. Use `scripts/remote/vm 'cat <log>'` for the full log.
- Run one build at a time. Build only your own modules. If a dependency owned
  by another stream fails, report it instead of fixing it.
- Typical turnaround is 15-90 seconds. Keep files small (100-300 lines) so
  each rebuild is cheap, and split long developments into several modules.
- To check a goal state, add a temporary `trace_state`/`#check` and read the
  full log; remove it afterwards.
- Mathlib source for searching is local: `lean/.lake/packages/mathlib/Mathlib`
  (use Grep there). Lean 4.34.0, Mathlib `5ed2965`.
- If the VM reports a corrupted `.olean` (two builds raced), delete that one
  artifact on the VM under `~/erdos513/lean/.lake/build/` and rebuild.

## Lean style in this repository

Look at any two existing files first (for example `ThreeKnotDuality.lean` and
`SurrogateNormsTransport.lean`). Conventions: header comment naming the paper
and "Prepared with AI assistance."; `namespace Erdos513.<ModuleName>`;
`noncomputable section` where needed; compact tactic proofs; explicit
`simp only [...]` lists; no linter suppression needed (warnings are fine).
Practical notes from earlier work: `Rat.cast_ite` does not exist (use
`apply_ite`); `Continuous.prodMk` is camel case; give explicit function types
in integral/continuity compositions; do semantic rewrites before unfolding
definitions; `Complex.div_ofReal_re/im` handle real denominators.

## Checkpointing and reporting

- Keep `notes/push_20261125/<your-stream>.md` current (update at least every
  30-45 minutes of work): files created, exact statements already proved
  (copy the Lean signatures), what is in progress, what remains, any decision
  another stream must know. A successor must be able to resume from it.
- Within your first 30 minutes, write the exact Lean statement(s) of your
  deliverable(s) into that notes file, even before they are proved, so other
  streams can program against them.
- A file is STABLE once you list it as such in your notes; never edit a
  stable file afterwards (add a new file instead), because others import it.
- Final report (your last message): files and line counts; the exact
  signatures of delivered theorems; build status of each module on the VM;
  everything that is NOT done, stated plainly; anything surprising.
- If you are blocked for more than about 30 minutes on one point, write it
  down, narrow the deliverable honestly (explicit hypothesis), and move on.

## Attribution

Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0). New work here is
AI-assisted formalization. Keep those credits in new file headers.
