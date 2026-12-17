module

import StatMech
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Check the declarations actually imported from both library trees. In a module
import, exported proofs can have their bodies hidden. Filtering on isTheorem would
miss them. Lean stores the transitive dependencies even when the body is hidden. -/
open Lean

run_cmd do
  let env ← getEnv
  let roots := #[`StatMech, `OAI]
  let mut checked : Nat := 0
  let mut modules : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless roots.any (·.isPrefixOf mod) do continue
    modules := modules.insert mod
    for decl in data.constants do
      for dep in ← collectAxioms decl.name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "{decl.name} depends on {dep}"
      checked := checked + 1
  for root in roots do
    for file in ← System.FilePath.walkDir root.toString do
      unless file.extension == some "lean" do continue
      let mod := (String.intercalate "." (file.withExtension "").components).toName
      unless modules.contains mod do
        throwError "{file} is missing from the StatMech imports"
  if checked == 0 then throwError "Empty library"
  logInfo m!"Axiom audit passed for {checked} declarations in {modules.size} modules."
