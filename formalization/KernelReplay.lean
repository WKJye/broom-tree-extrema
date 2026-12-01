import Lean.Replay
import Lean.Util.Path

open Lean

private def projectModules : Array Lean.Name :=
  (((include_str "sources.tsv").splitOn "\n").drop 1 |>.filterMap
    fun line => if line.isEmpty then none else some ((line.splitOn "\t").head!).toName).toArray

/-- Recheck each project module in the environment of its direct imports. -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root := (args.head?.getD "P01").toName
  unless root == `P01 || projectModules.contains root do
    throw <| IO.userError s!"Unknown replay target: {root}"
  let full ← importModules #[{ module := root }] {}
  let mut modules := 0
  let mut total := 0
  let chosen := (full.header.moduleNames.zip full.header.moduleData).filter fun (mod, _) =>
    projectModules.contains mod && (root == `P01 || mod == root)
  for (mod, data) in chosen do
    let mut declarations : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then continue
      if ci matches .axiomInfo _ then throw <| IO.userError s!"Unexpected project axiom: {ci.name}"
      declarations := declarations.insert ci.name ci
    withImportModules data.imports {} fun base => do
      if base.header.moduleNames.contains mod then throw <| IO.userError s!"Circular input: {mod}"
      let checked ← Lean.Environment.replay declarations base
      for name in declarations.keys do
        unless checked.contains name do throw <| IO.userError s!"Missing after replay: {name}"
    modules := modules + 1
    total := total + declarations.size
    IO.println s!"{mod}: {declarations.size} logical declarations"
    (← IO.getStdout).flush
  let expected := if root == `P01 then 99 else 1
  unless modules == expected do throw <| IO.userError s!"Expected {expected} project modules, found {modules}"
  IO.println s!"Kernel replay accepted {total} logical declarations in {modules} mathematical modules."
