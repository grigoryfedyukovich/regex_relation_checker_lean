import RegexRel
import RegexRel.OneReader
import Lean.Util.CollectAxioms

/-!
# Transitive axiom gate

Every theorem in this project's public namespace (and its private namespace)
is inspected through the kernel environment. Only Lean's standard propositional
extensionality, classical choice and quotient soundness axioms are allowed.
An admitted proof, a new assumption, or a native-evaluation trust axiom fails
the build. Runtime `#eval` examples are not counted as proof certificates.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let entries := env.constants.toList.filter fun (name, _) =>
    (`RegexRel).isPrefixOf name || name.toString.startsWith "_private.RegexRel."
  let entries := entries.mergeSort fun a b => a.1.toString ≤ b.1.toString
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in entries do
    if info.isAxiom then
      throwError "Project axiom is forbidden: {name}"
    if getOriginalConstKind? env name == some .thm then
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"
      logInfo m!"AXIOMS {name}: {axioms}"
      count := count + 1
  logInfo m!"AUDIT PASSED: {count} project theorems; allowed axioms only."
