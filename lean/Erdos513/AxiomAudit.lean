/-
Audit every imported project theorem, not just a hand-picked sample.
This command is a reporting/build gate; it is not used to prove mathematics.
-/
import Erdos513
import Lean.Util.CollectAxioms

open Lean Elab Command

elab "#audit_erdos513_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if name.toString.startsWith "Erdos513." || name.toString.startsWith "Mt51a." then
      match info with
      | .thmInfo _ =>
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Unapproved axiom dependency in {name}: {ax}"
        logInfo m!"{name}: {axioms}"
        count := count + 1
      | .axiomInfo _ =>
        throwError "Unexpected project axiom declaration: {name}"
      | _ => pure ()
  logInfo m!"PASS: audited {count} imported project theorem declarations."
  logInfo "Full sharp target is a proposition definition, not a proved theorem."

#audit_erdos513_axioms
