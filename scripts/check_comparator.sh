#!/usr/bin/env bash
# Copyright (c) 2026 Matteo Cipollina. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Matteo Cipollina
#
# The comparator judge's comparison, replicated without its sandbox, to run before it (the judge
# needs landrun, which is Linux-only). From the types of the theorems of comparator.json it walks
# every used constant, looking each up by name, under
# `import Challenge` and under `import Solution`: a listed theorem is recorded by its universe
# parameters and type and not entered, every other constant whole (kind, universe parameters, type,
# value, reducibility hints, safety, inductive data), continuing through its type and value. The
# two records must be identical, and each theorem of Solution may use only the permitted axioms.
# Terms are compared by hash, which ignores binder names as the judge's `Expr` equality does, so
# this is a preliminary check; the judge is the certificate. Run after
# `lake build Challenge Solution`.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/walk.lean" <<'LEAN'
open Lean Elab Command

def kindName : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "ax" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec" | .quotInfo _ => "quot"

/-- What the judge compares beyond type and value. -/
def extra : ConstantInfo → String
  | .defnInfo v =>
    let h := match v.hints with
      | .abbrev => "abbrev"
      | .opaque => "opaque"
      | .regular n => s!"regular {n}"
    s!"{h} {repr v.safety} {v.all}"
  | .inductInfo v =>
    s!"{v.numParams} {v.numIndices} {v.all} {v.ctors} {v.numNested} {v.isRec} {v.isUnsafe} \
      {v.isReflexive}"
  | .ctorInfo v => s!"{v.induct} {v.cidx} {v.numParams} {v.numFields} {v.isUnsafe}"
  | .recInfo v =>
    s!"{v.all} {v.numParams} {v.numIndices} {v.numMotives} {v.numMinors} \
      {v.rules.map fun r => (r.ctor, r.nfields, hash r.rhs)} {v.k} {v.isUnsafe}"
  | .quotInfo _ => "quot"
  | .opaqueInfo v => s!"{v.isUnsafe} {v.all}"
  | .thmInfo v => s!"{v.all}"
  | .axiomInfo v => s!"{v.isUnsafe}"

elab "#walk" : command => do
  let env ← getEnv
  let some outPath ← IO.getEnv "WALK_OUT" | throwError "walk: set WALK_OUT"
  let config ← IO.FS.readFile "comparator.json"
  let names ← match Json.parse config >>= (·.getObjVal? "theorem_names") >>= (·.getArr?) with
    | .ok arr => pure arr
    | .error e => throwError "walk: comparator.json: {e}"
  let targets ← names.mapM fun j => match j.getStr? with
    | .ok s => pure s.toName
    | .error _ => throwError "walk: comparator.json: a theorem name is not a string"
  let targetSet : Std.HashSet Name := targets.foldl (·.insert ·) {}
  if targets.isEmpty || targetSet.size != targets.size then
    throwError "walk: comparator.json must list distinct theorem names"
  -- On the Solution side, each theorem may use only the permitted axioms, as the judge requires.
  if (← IO.getEnv "CHECK_AXIOMS") == some "1" then
    let permitted ← match Json.parse config >>= (·.getObjVal? "permitted_axioms") >>= (·.getArr?)
      with
      | .ok arr => pure (arr.filterMap fun j => (j.getStr?).toOption.map String.toName)
      | .error e => throwError "walk: comparator.json: {e}"
    for t in targets do
      for a in ← collectAxioms t do
        unless permitted.contains a do throwError "walk: {t} uses the axiom {a}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := targets
  let mut rows : Array String := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n
      | rows := rows.push s!"{n}\tMISSING"; continue
    let lps := toString ci.levelParams
    if targetSet.contains n then
      rows := rows.push s!"{n}\ttarget\t{kindName ci}\t{lps}\t{hash ci.type}"
      for u in ci.type.getUsedConstants do
        if !seen.contains u then stack := stack.push u
    else
      let value? := ci.value? (allowOpaque := true)
      let vh := match value? with
        | some v => toString (hash v)
        | none => "-"
      rows := rows.push s!"{n}\t{kindName ci}\t{lps}\t{hash ci.type}\t{vh}\t{extra ci}"
      let mut used := ci.type.getUsedConstants
      if let some v := value? then used := used ++ v.getUsedConstants
      match ci with
      | .inductInfo v => used := used ++ (v.ctors ++ v.all).toArray
      | .recInfo v => for r in v.rules do used := used ++ r.rhs.getUsedConstants
      | _ => pure ()
      for u in used do
        if !seen.contains u then stack := stack.push u
  IO.FS.writeFile outPath ("\n".intercalate (rows.qsort (· < ·)).toList ++ "\n")

#walk
LEAN
for side in Challenge Solution; do
  { echo "import $side"; cat "$tmp/walk.lean"; } > "$tmp/$side.lean"
  check=""; [ "$side" = Solution ] && check=1
  CHECK_AXIOMS=$check WALK_OUT="$tmp/$side.txt" lake env lean "$tmp/$side.lean" \
    > "$tmp/$side.log" 2>&1 || {
    echo "FAIL: the walk did not run under import $side"; cat "$tmp/$side.log"; exit 1; }
done
if grep -q $'\tMISSING' "$tmp/Challenge.txt" "$tmp/Solution.txt"; then
  echo "FAIL: constants reached on one side are missing:"
  grep -h $'\tMISSING' "$tmp/Challenge.txt" "$tmp/Solution.txt" | head -40
  exit 1
fi
if diff -q "$tmp/Challenge.txt" "$tmp/Solution.txt" > /dev/null; then
  echo "comparator walk: $(wc -l < "$tmp/Challenge.txt" | tr -d ' ') constants identical by name," \
    "$(grep -c $'\ttarget\t' "$tmp/Challenge.txt") theorems by type, Solution axioms permitted"
else
  echo "FAIL: the constants reached from the theorems differ between Challenge and Solution"
  diff "$tmp/Challenge.txt" "$tmp/Solution.txt" | head -60
  exit 1
fi
