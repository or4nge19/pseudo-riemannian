/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/

/-!
# The judge's constant walk, replicated

Not compiled on its own: `scripts/check_shared_constants.sh` writes `import Challenge` or
`import Solution` before this file, runs it under each, and diffs the two outputs. Starting from
the constants in the type of every theorem of `comparator/config.json`, it walks every used
constant transitively, looking each up by name: a reached constant that is itself one of those
theorems is recorded by its universe parameters and type alone and not entered; every other reached
constant is recorded whole (kind, universe parameters, type, value, reducibility hints, safety, the
`all` list, inductive data) and the walk continues through its type and value. This is the
comparison the comparator judge makes on the exported environments (`Comparator/Compare.lean`), so a
difference here is one the judge rejects: a copy whose universe parameters are named differently,
an instance found along a different path, an auxiliary declaration numbered differently, a
definition missing from the Challenge.

Terms are recorded by their hash, which ignores binder names as the judge's `Expr` equality does.
The output path is the environment variable `SHARED_CONSTANTS_OUT`.
-/

open Lean Meta Elab Command

namespace SharedConstants

/-- The kind of a constant. -/
def kindName : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "ax"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

/-- The data of a constant beyond its type and value: what the judge compares as a whole. -/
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
  | .quotInfo v =>
    match v.kind with
    | .type => "type"
    | .ctor => "ctor"
    | .lift => "lift"
    | .ind => "ind"
  | .opaqueInfo v => s!"{v.isUnsafe} {v.all}"
  | .thmInfo v => s!"{v.all}"
  | .axiomInfo v => s!"{v.isUnsafe}"

elab "#shared_constants" : command => do
  let env ← getEnv
  let some outPath ← IO.getEnv "SHARED_CONSTANTS_OUT"
    | throwError "shared constants: set SHARED_CONSTANTS_OUT"
  let config ← IO.FS.readFile "comparator/config.json"
  let targets ← match Json.parse config >>= (·.getObjVal? "theorem_names") >>= (·.getArr?) with
    | .ok arr => pure (arr.filterMap fun j => (j.getStr?).toOption.map String.toName)
    | .error e => throwError "shared constants: config.json: {e}"
  let targetSet : Std.HashSet Name := targets.foldl (·.insert ·) {}
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := targets
  let mut rows : Array String := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n
      | rows := rows.push s!"{n}\tMISSING"
        continue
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
      for u in ci.type.getUsedConstants do
        if !seen.contains u then stack := stack.push u
      if let some v := value? then
        for u in v.getUsedConstants do
          if !seen.contains u then stack := stack.push u
      match ci with
      | .inductInfo v =>
        for c in v.ctors ++ v.all do
          if !seen.contains c then stack := stack.push c
      | .recInfo v =>
        for r in v.rules do
          for u in r.rhs.getUsedConstants do
            if !seen.contains u then stack := stack.push u
      | _ => pure ()
  let sorted := rows.qsort (· < ·)
  IO.FS.writeFile outPath ("\n".intercalate sorted.toList ++ "\n")
  logInfo m!"shared constants: {rows.size} constants reached from {targets.size} theorems"

end SharedConstants

#shared_constants
