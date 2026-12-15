#!/usr/bin/env bash
# Copyright (c) 2026 Matteo Cipollina. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Matteo Cipollina
#
# Local preliminary check after lake build Challenge Solution. The independent
# Linux judge also runs the comparison in its sandbox.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Walk.lean" <<'LEAN'
import Lean

/-!
# Preliminary comparison of Challenge and Solution

After building both modules, run `scripts/check_comparator.sh`. Load each module into
its own kernel environment so their declarations can have the same names. Compare
the exported problem, then check the dependencies of the proofs separately.
This runs locally without the Linux comparator's sandbox.
-/

open Lean

namespace Comparator

def lookup (env : Environment) (n : Name) : IO ConstantInfo := do
  let some ci := env.checked.get.find? n | throw (IO.userError s!"missing declaration {n}")
  return ci

/-- Include opaque values, mutual inductives and reduction rules. -/
def dependencies (ci : ConstantInfo) : Array Name := Id.run do
  let mut used := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
  match ci with
  | .inductInfo v => used := used ++ (v.ctors ++ v.all).toArray
  | .recInfo v => for r in v.rules do used := used ++ r.rhs.getUsedConstants
  | _ => pure ()
  return used

def validate (env : Environment) (side : Name) (targets : Std.HashSet Name) : IO Unit := do
  let some idx := env.getModuleIdx? side | throw (IO.userError s!"missing module {side}")
  if side == `Challenge then
    for ci in env.header.moduleData[idx.toNat]!.constants do
      if (ci.value? (allowOpaque := true)).any (·.hasSorry) && !targets.contains ci.name then
        throw (IO.userError s!"unlisted placeholder {ci.name}")
  for t in targets do
    let .thmInfo info ← lookup env t | throw (IO.userError s!"expected theorem {t} in {side}")
    unless env.getModuleIdxFor? t == some idx do
      throw (IO.userError s!"{t} was not declared in {side}")
    if side == `Challenge && !info.value.hasSorry then
      throw (IO.userError s!"expected a challenge placeholder at {t}")

/-- A target contributes its signature alone. Equality of all other declarations
includes their values, level parameters, safety, reducibility and inductive data.
Lean compares expressions up to binder names and binder annotations. -/
def comparePair (target : Bool) (a b : ConstantInfo) : IO (Array Name) := do
  if target then
    unless a.levelParams == b.levelParams && a.type == b.type do
      throw (IO.userError s!"target signature differs at {a.name}")
    return a.type.getUsedConstants
  unless a == b do throw (IO.userError s!"dependency differs at {a.name}")
  return dependencies a

/-- Only traverse one graph after comparing each node. A different set of outgoing
edges would already make the declarations unequal. -/
def walk (env : Environment) (targets : Std.HashSet Name)
    (visit : ConstantInfo → IO (Array Name)) : IO Nat := do
  let mut seen : Std.HashSet Name := {}
  let mut stack := targets.toArray
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    for dep in ← visit (← lookup env n) do
      if !seen.contains dep then stack := stack.push dep
  return seen.size

/-- Use the full kernel environment to follow the proofs, including opaque bodies. -/
def checkProofs (s : Environment) (targets : Std.HashSet Name) (allowed : Array Name) : IO Nat :=
  walk s targets fun ci ↦ do
    if let .axiomInfo _ := ci then
      unless allowed.contains ci.name do throw (IO.userError s!"forbidden axiom {ci.name}")
    return dependencies ci

end Comparator

open Comparator

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile "comparator.json"))
  for (field, expected) in [("challenge_module", "Challenge"), ("solution_module", "Solution")] do
    let name ← IO.ofExcept (config.getObjValAs? String field)
    unless name == expected do throw (IO.userError s!"expected {expected} for {field}")
  let names ← IO.ofExcept (config.getObjValAs? (Array String) "theorem_names")
  let targets := Std.HashSet.ofArray (names.map String.toName)
  if targets.isEmpty || targets.size != names.size then
    throw (IO.userError "expected distinct theorem names")
  let axs ← IO.ofExcept (config.getObjValAs? (Array String) "permitted_axioms")
  let allowed := axs.map String.toName
  for ax in allowed do
    unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
      throw (IO.userError s!"unsupported permitted axiom {ax}")
  let c ← importModules #[{module := `Challenge}] {}
  validate c `Challenge targets
  let s ← importModules #[{module := `Solution}] {}
  validate s `Solution targets
  let count ← walk c targets fun a ↦ do
    comparePair (targets.contains a.name) a (← lookup s a.name)
  let proofs ← checkProofs s targets allowed
  IO.println s!"comparator walk: {count} declarations matched, {targets.size} theorems by type, \
    {proofs} Solution declarations checked for axioms"
LEAN
lake env lean --run "$tmp/Walk.lean"
