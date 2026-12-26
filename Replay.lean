import Lean.CoreM
import Lean.Replay

/-!
# Kernel replay in one environment

Read all parts of every compiled library module, including the private
declarations. Build a kernel environment from only the external imports,
then replay the library using Lean's standard kernel replay function.
Like Lean's standalone checker, this is not an independent kernel.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← IO.FS.readFile "Idempotent_Ultrafilters.lean"
  let stem := "public import Idempotent_Ultrafilters."
  let mods := (src.splitOn "\n").filterMap fun l =>
    if l.startsWith stem then some (l.drop "public import ".length).toString.toName else none
  if mods.isEmpty then throw (IO.userError "no modules")
  let mut deps : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for m in mods do
    let f ← findOLean m
    let mut files := #[f]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let g := level.adjustFileName f
      if ← g.pathExists then files := files.push g
    let parts ← readModuleDataParts files
    let some (md, _) := parts.back? | throw (IO.userError s!"no data: {m}")
    for part in parts do
      for dep in part.1.imports do
        if (`Idempotent_Ultrafilters).isPrefixOf dep.module && !mods.contains dep.module then
          throw (IO.userError s!"missing library module {dep.module} imported by {m}")
        unless (`Idempotent_Ultrafilters).isPrefixOf dep.module || deps.any (·.module == dep.module) do
          deps := deps.push { module := dep.module }
    for ci in md.constants do
      cs := cs.insert ci.name ci
  IO.println s!"Loaded {mods.length} modules, {cs.size} constants, {deps.size} direct external imports."
  let (_, state) ← importModulesCore deps |>.run
  let env ← finalizeImport state deps {} 0 false false (isModule := false)
  let k := env.toKernelEnv
  let mut skipped := 0
  for (name, ci) in cs do
    if ci.isUnsafe || ci.isPartial then
      if ci.isTheorem then throw (IO.userError s!"theorem skipped: {name}")
      unless name.toString.endsWith "._unsafe_rec" || name.toString.endsWith "._impl" do
        throw (IO.userError s!"unexpected unchecked constant: {name}")
      skipped := skipped + 1
    if k.find? name |>.isSome then throw (IO.userError s!"already present: {name}")
    if ci.isAxiom then throw (IO.userError s!"local axiom: {name}")
  let result ← k.replay cs
  let mut n := 0
  for (name, ci) in cs do
    unless ci.isUnsafe || ci.isPartial do
      unless (result.find? name).isSome do throw (IO.userError s!"not replayed: {name}")
      n := n+1
  unless n + skipped == cs.size do throw (IO.userError "constant count mismatch")
  IO.println s!"Excluded {skipped} compiler helpers; no excluded theorems."
  IO.println s!"Kernel replay passed for {n} checked constants."
