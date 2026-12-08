/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
import Lean
import PseudoRiemannian

/-!
# Compare the port with the compiled DSO geometry

Run with `DSO_CHECKOUT=/path/to/built/DSO lake env lean scripts/CheckDSOPort.lean`.
The source tree at the extraction revision determines the entry points. The compiled DSO imports
determine their transitive DSO dependencies. Each public source declaration must be usable at
its original type in the environment of the standalone package. For a generalized instance,
instance search must produce that same declaration at the original type.
-/

open Lean Meta System

namespace CheckDSOPort

private def revision := "a78067faed28a9bb33a6b0952d8843e078dbe01f"

private def git (checkout : FilePath) (args : Array String) : IO String := do
  let result ← IO.Process.output { cmd := "git", args := #["-C", checkout.toString] ++ args }
  if result.exitCode != 0 then
    throw <| IO.userError s!"Reference checkout failed 'git {args}': {result.stderr}"
  return result.stdout.trimAscii.toString

private def portName : Name → Name
  | .anonymous => .anonymous
  | .num p k => .num (portName p) k
  | .str p s => .str (portName p) <|
      if s == "DeSitterObservers" then "PseudoRiemannian"
      else if s.endsWith "_deSitterObservers" then
        (s.dropEnd "_deSitterObservers".length).toString ++ "_pseudoRiemannian"
      else if s.endsWith "_noether" then
        (s.dropEnd "_noether".length).toString ++ "_pseudoRiemannian"
      else s

private def portType (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => some (.const (portName n) ls)
    | _ => none

/-- The kernel checks a temporary alias with the source type and the ported value. -/
private def checkAtType (env : Kernel.Environment) (params : List Name)
    (ty value : Expr) : Except Kernel.Exception Kernel.Environment :=
  env.addDeclCore 0 65536 (.defnDecl {
    name := `CheckDSOPort.checkedAlias
    levelParams := params
    type := ty
    value
    hints := .abbrev
    safety := .safe }) none

#eval show MetaM Unit from do
  let some root ← IO.getEnv "DSO_CHECKOUT" | throwError "Set DSO_CHECKOUT to a built DSO checkout"
  let checkout : FilePath := root
  let entries ← git checkout #["ls-tree", "-r", "--name-only", revision, "--",
    "DeSitterObservers/ToMathlib/Geometry/Manifold", "DeSitterObservers/FLRW",
    "DeSitterObservers/DeSitterSpace.lean", "DeSitterObservers/JT/Action.lean",
    "DeSitterObservers/SdS/Vacuum.lean"]
  let mut todo := ((entries.splitOn "\n").filter (·.endsWith ".lean")).toArray.map fun path ↦
    ((path.dropEnd 5).toString.replace "/" ".").toName
  let mut visited : NameSet := {}
  let mut sources := #["lean-toolchain", "lakefile.toml", "lake-manifest.json"]
  let mut equalTypes := 0
  let mut conversions := 0
  let mut specializations := 0
  let env ← getEnv
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if visited.contains m then continue
    visited := visited.insert m
    sources := sources.push (modToFilePath "." m "lean").toString
    let (data, _) ← readModuleData (modToFilePath (checkout / ".lake/build/lib/lean") m "olean")
    for imp in data.imports do
      if imp.module.getRoot == `DeSitterObservers then todo := todo.push imp.module
    for ci in data.constants do
      if ci.name.isInternal || isPrivateName ci.name then continue
      let n := portName ci.name
      let some target := env.find? n | throwError "{m}: missing {n}"
      let ty := portType ci.type
      if ty == target.type && ci.levelParams == target.levelParams then
        equalTypes := equalTypes + 1
        continue
      let v := Expr.const n (ci.levelParams.map Level.param)
      match checkAtType env.toKernelEnv ci.levelParams ty v with
      | .ok _ => conversions := conversions + 1
      | .error e =>
        unless ← isInstance n do throwError "{m}: {n}: {e.toMessageData {}}"
        let specialized ← forallTelescope ty fun xs result => do
          let instanceTerm ← synthInstance result
          unless instanceTerm.getAppFn.constName? == some n do
            throwError "{m}: {n} no longer provides its original instance"
          mkLambdaFVars xs instanceTerm
        match checkAtType env.toKernelEnv ci.levelParams ty specialized with
        | .ok _ => specializations := specializations + 1
        | .error cause => throwError "{m}: {n}: {cause.toMessageData {}}"
  if visited.isEmpty || equalTypes == 0 then throwError "No DSO geometry declarations were read"
  let _ ← git checkout (#["diff", "--quiet", revision, "--"] ++ sources)
  IO.println s!"{visited.size} DSO modules, {equalTypes} alpha-equivalent declaration types, \
    {conversions} checked by kernel conversion and {specializations} by instance specialization"

end CheckDSOPort
