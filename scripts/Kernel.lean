import Lean.Replay
import Lean.Util.Path

open Lean

/- Read the exact list of external imports, then give the kernel the declarations
from each module's most private data, in the project's dependency order. No
project module is imported as a trusted dependency of this replay. -/
def readPlan (path : System.FilePath) : IO (Array Name) := do
  let mut names := #[]
  for line in (← IO.FS.lines path) do
    let n := line.trimAscii.toString.toName
    if n.isAnonymous || names.contains n then throw <| IO.userError s!"invalid entry {n}"
    names := names.push n
  if names.isEmpty then throw <| IO.userError "empty plan"
  return names

def main (args : List String) : IO Unit := do
  let [deps, plan] := args | throw <| IO.userError "expected external and project module lists"
  initSearchPath (← findSysroot)
  let external ← readPlan deps
  let project ← readPlan plan
  let base ← importModules (external.map fun n => {module := n}) {} 0
  for m in base.header.moduleNames do
    if (`RegexRel).isPrefixOf m then throw <| IO.userError s!"unexpected project import {m}"
  let mut kernel := base.toKernelEnv
  let mut seen := #[]
  let mut count := 0
  for m in project do
    unless (`RegexRel).isPrefixOf m do throw <| IO.userError s!"invalid project module {m}"
    if let some dir ← IO.getEnv "REGEXREL_READY_DIR" then
      let marker := System.FilePath.mk dir / m.toString
      while !(← marker.pathExists) do IO.sleep 1000
    let path ← findOLean m
    let mut files := #[path]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let p := level.adjustFileName path
      if ← p.pathExists then files := files.push p
    let parts ← readModuleDataParts files
    let some (data, _) := parts.back? | throw <| IO.userError s!"missing {m}"
    unless data.constNames.size == data.constants.size do throw <| IO.userError s!"length mismatch {m}"
    let some (header, _) := parts[0]? | throw <| IO.userError s!"missing header {m}"
    for i in header.imports do
      unless seen.contains i.module || base.header.moduleNames.contains i.module do
        throw <| IO.userError s!"{m} before {i.module}"
    let mut entries := {}
    for name in data.constNames, info in data.constants do
      if name != info.name || info.isAxiom then throw <| IO.userError s!"invalid {name} in {m}"
      entries := entries.insert name info
    kernel ← kernel.replay entries
    let mut checked := 0
    let mut theorems := 0
    for ci in data.constants do
      if let .thmInfo _ := ci then
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"excluded theorem {ci.name}"
        theorems := theorems + 1
      if !ci.isUnsafe && !ci.isPartial then
        if (kernel.find? ci.name).isNone then throw <| IO.userError s!"missing replayed constant {ci.name}"
        checked := checked + 1
    seen := seen.push m
    count := count + checked
    IO.println s!"checked {m} {checked} {theorems} {data.constNames.size - checked}"
    (← IO.getStdout).flush
  IO.println s!"Kernel replay complete. {seen.size} modules, {count} eligible constant entries."
