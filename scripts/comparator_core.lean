/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
import PseudoRiemannian

/-!
# Comparator core: extraction and the kernel census

Run from the repository root as `lake env lean scripts/comparator_core.lean`, with the library's
`leanOptions` as `-D` flags (as `scripts/check_comparator_core.sh` passes them) and the environment
variable `COMPARATOR_CORE_OUT` set to a directory. Reads `comparator/core.txt` (or the file
`COMPARATOR_CORE_FILE` names): the library definitions under `== definitions` (structures, classes
and inductive types included: such a command is copied whole, with what it declares) and the
certified theorems under `== rows`. Writes into that directory:

* `Challenge/…/X.lean`, listed in `mirrors.txt`: the **mirror** of every library module
  `PseudoRiemannian.….X` that declares a listed declaration, the module
  `comparator.Challenge.….X`. It carries the library file's copyright header, imports every module
  outside the library that a library module of `X`'s import closure imports directly, and the
  mirrors of the mirrored modules in that closure, and holds the listed declarations of `X` in
  source order, each the library's source text at the range Lean records for it, under its own
  name, inside the scopes and context it is declared in (below); a row's proof is `sorry`;
* `imports.lean`: the imports of `comparator/Challenge.lean`, every mirror;
* `solution.lean`: the imports of `comparator/Solution.lean`, the library modules declaring rows;
* `theorems.txt`: the `theorem_names` of `comparator/config.json`: the rows, then every theorem
  Lean abstracted from a listed declaration (`D._proof_i`), which the judge then compares by
  statement;
* `kernel.txt`: the census — for every row, the library definitions and theorem statements its
  statement reaches (through types, definition values and the auxiliary declarations Lean
  generates for them, stopping at theorems), with their source lines.

The list must be closed: everything a listed declaration reaches through its type, its value and
the auxiliary declarations Lean generated for it is listed. A dependency on another declaration's
auxiliary definition (`X.match_i`) is a dependency on `X`; an abstracted proof `X._proof_i` is
not, its statement and proof are walked.

**Why mirrors.** The judge looks constants up by name and compares them whole, so a copy must be
the library's constant exactly: name, universe parameter names, type, value, and the names and
statements of the auxiliary declarations it cites. Lean elaborates a module file differently from a
plain one (the abstracted proofs of a definition are not the same), and it reuses an abstracted
proof for every later obligation of the same statement *in the same file* (`IsTopologicalAddGroup
F` in one file's definitions, `RingHomIsometric (RingHom.id 𝕜)` in another's). A copy therefore
sits in a module, in a mirror of its own file, after the copies that precede it there, and sees
the outside modules its file saw.

**Context.** The declaration's file is parsed with Lean's own parser, command by command, in the
library's environment, and every command that shapes the scope is elaborated as the file does:
`section` (with its `@[expose]`, `public`, `noncomputable` header), `namespace`, `end`, `open`,
`universe`, `variable`, `include`, `omit`, `set_option`, a `local` notation and a `local` attribute,
and the `… in` prefixes of the declaration. A copy reopens the scopes in force, as the file opens
them, and issues in each what the file issued there:

* every `universe` command, and every `variable` command whole: `Type*` names its universe by its
  position among the section's universe variables, so a copy keeps every binder that may name one.
  A binder whose type cites a library constant the mirror does not declare before the copy is
  dropped (Lean could not have included it: the list is closed), and with it the binders that
  update it; such a binder must name no universe;
* every `include` and `omit`, with the names of dropped binders removed;
* every `open`, with the namespaces the mirror does not have at that point removed;
* every `local` notation whose leading atom occurs in the declaration or in what is kept of its
  context; every `local` attribute command whose constants the mirror declares.

A declaration in scope of a `set_option` command of its file, or under a `set_option … in` prefix,
is refused: its copy would elaborate without the option; so is one under an `… in` prefix that is
not a context command above, and a `private` one, whose name carries its module.

Whether a copy *is* its original is not decided here: `scripts/check_shared_constants.sh` walks the
judge's comparison, by name, over the environments of `comparator.Challenge` and
`comparator.Solution`. `scripts/check_comparator_core.sh` runs this and diffs against the
committed files.
-/

open Lean Meta Elab Command

namespace ComparatorCore

/-- Trailing whitespace removed. -/
def rtrim (s : String) : String := toString s.trimAsciiEnd

/-- Surrounding whitespace removed. -/
def strip (s : String) : String := toString s.trimAscii

/-! ## Text -/

/-- `s` with comments and the contents of string literals blanked (line breaks kept), for token
search only. -/
def codeOnly (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array Char := #[]
  let mut i := 0
  let mut depth := 0
  let mut inStr := false
  while i < cs.size do
    let c := cs[i]!
    let n := cs[i + 1]?.getD ' '
    if depth > 0 then
      if c == '/' && n == '-' then
        depth := depth + 1
        out := out.push ' ' |>.push ' '
        i := i + 2
      else if c == '-' && n == '/' then
        depth := depth - 1
        out := out.push ' ' |>.push ' '
        i := i + 2
      else
        out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
    else if inStr then
      if c == '\\' then
        out := out.push ' ' |>.push ' '
        i := i + 2
      else
        out := out.push (if c == '"' then c else ' ')
        if c == '"' then inStr := false
        i := i + 1
    else if c == '-' && n == '-' then
      while i < cs.size && cs[i]! != '\n' do
        out := out.push ' '
        i := i + 1
    else if c == '/' && n == '-' then
      depth := 1
      out := out.push ' ' |>.push ' '
      i := i + 2
    else
      if c == '"' then inStr := true
      out := out.push c
      i := i + 1
  return String.ofList out.toList

/-- Whether the notation atom `atom` occurs in `text` as a token: not glued to an identifier on a
side where the atom itself is identifier-like. -/
def occurs (atom text : String) : Bool := Id.run do
  if atom.isEmpty then return false
  let parts := text.splitOn atom
  let a0 := atom.front
  let a1 := atom.back
  for i in [0:parts.length - 1] do
    let before := parts[i]!
    let after := parts[i + 1]!
    let okL := !isIdRest a0 || before.isEmpty || !isIdRest before.back
    let okR := !isIdRest a1 || after.isEmpty || !isIdRest after.front
    if okL && okR then return true
  return false

/-! ## The library -/

/-- A constant of a library module. -/
def isLibrary (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!.getRoot == `PseudoRiemannian
  | none => false

/-- Whether a name is one of the auxiliary declarations Lean generates. -/
def isAux (n : Name) : Bool :=
  n.isInternalDetail || n.isInternal || (`_private).isPrefixOf n ||
    match n with
    | .str _ s => s == "congr_simp"
    | _ => false

/-- The library constants of an expression. -/
def libConsts (env : Environment) (e : Expr) : Array Name :=
  e.getUsedConstants.filter (isLibrary env)

/-! ## Context -/

/-- One identifier of a `variable` binder group: as written, its name (anonymous for an instance
binder without one), whether it declares a new section variable or updates the annotation of an
earlier one, and the library constants of its elaborated type (a new variable only). -/
structure VarId where
  text : String
  name : Name
  isNew : Bool
  consts : Array Name := #[]
  deriving Inhabited

/-- A binder group of a `variable` command: its text, the text before its first identifier, its
identifiers, and the text from its last identifier on. -/
structure VarGroup where
  full : String
  opening : String
  ids : Array VarId
  tail : String
  deriving Inhabited

/-- A context command of a source file. -/
inductive CtxCmd where
  | «open» (text : String)
  | «universe» (text : String)
  | «variable» (text : String) (groups : Array VarGroup)
  | «include» (names : Array Name)
  | «omit» (text : String)
  /-- A `local` notation, with its leading atom. -/
  | notation (text atom : String)
  /-- A `local` attribute command, with the constants it names. -/
  | attribute (text : String) (consts : Array Name)
  | option (text : String)
  deriving Inhabited

/-- A scope frame: one component of a `section` or `namespace`, and the context commands issued
in it. -/
structure Frame where
  namespaceName : Option Name := none
  /-- The command that opens it as the file writes it (`@[expose] public section`, `section A`,
  `namespace A`), for one component; none for the file's own scope. -/
  header : Option String := none
  /-- The command that closes it. -/
  endText : String := "end"
  cmds : Array CtxCmd := #[]
  deriving Inhabited

/-- A declaration as extracted: its namespace chain, its context (the commands in force at it, in
source order), and its source text. -/
structure Extracted where
  name : Name
  /-- The library module declaring it. -/
  module : Name
  /-- Its source line. -/
  line : Nat
  /-- The scopes in force at it, outermost first, each with the context commands issued in it; the
  last holds the `… in` prefixes of the declaration. -/
  frames : Array Frame
  /-- Its namespace chain. -/
  namespaces : List Name
  text : String
  /-- For a theorem, the text through its statement (before the `:=` of its value). -/
  statement : String
  /-- The source line of its command: declarations of one command (a `deriving` clause's instances
  and their parent) are one copy. -/
  site : Nat := 0
  /-- The other definitions its command declares (a `deriving` clause's instances, their parent). -/
  siblings : Array Name := #[]
  deriving Inhabited

/-- The parser context of the current scope. -/
def parserContext : CommandElabM Parser.ParserModuleContext := do
  let scope ← getScope
  let env ← getEnv
  return {
    env
    options := scope.opts
    currNamespace := scope.currNamespace
    openDecls := scope.openDecls }

/-- Parse and elaborate `text` command by command in the current state. -/
def elabText (text : String) : CommandElabM Unit := do
  let inputCtx := Parser.mkInputContext text "<replay>"
  withReader (fun ctx => { ctx with fileName := "<replay>", fileMap := inputCtx.fileMap })
    (go inputCtx)
where
  go (inputCtx : Parser.InputContext) : CommandElabM Unit := do
    let mut mps : Parser.ModuleParserState := {}
    repeat
      let pmctx ← parserContext
      let (cmd, mps', msgs) := Parser.parseCommand inputCtx pmctx mps {}
      mps := mps'
      for m in msgs.toList do logMessage m
      if Parser.isTerminalCommand cmd then break
      elabCommand cmd

/-- The source text `[b, e)` of `content`. -/
def slice (content : String) (b e : String.Pos.Raw) : String := String.Pos.Raw.extract content b e

/-- The source text of a syntax node. -/
def srcOf (content : String) (stx : Syntax) : String :=
  match stx.getPos?, stx.getTailPos? with
  | some b, some e => slice content b e
  | _, _ => ""

/-- The binder groups of a `variable` command, given the names of the variables in scope. -/
def varGroups (content : String) (stx : Syntax) (inScope : Std.HashSet Name) :
    Except String (Array VarGroup) := do
  let mut out := #[]
  let mut names := inScope
  for g in stx[1].getArgs do
    let full := srcOf content g
    let some gb := g.getPos? | throw "variable binder without position"
    let some ge := g.getTailPos? | throw "variable binder without position"
    if g.isOfKind ``Parser.Term.instBinder then
      let n := if g[1].getNumArgs > 0 then g[1][0].getId else .anonymous
      let ident : VarId := { text := full, name := n, isNew := true }
      out := out.push { full, opening := "", tail := "", ids := #[ident] }
      continue
    unless g.isOfKind ``Parser.Term.explicitBinder || g.isOfKind ``Parser.Term.implicitBinder ||
        g.isOfKind ``Parser.Term.strictImplicitBinder do
      throw s!"unsupported variable binder: {full}"
    let typeless := g[2].getNumArgs == 0
    let idStx := g[1].getArgs
    let some ib := idStx[0]!.getPos? | throw "variable identifier without position"
    let some ie := idStx.back!.getTailPos? | throw "variable identifier without position"
    let mut ids := #[]
    for i in idStx do
      let n := if i.isIdent then i.getId else .anonymous
      let isNew := !(typeless && names.contains n)
      ids := ids.push ({ text := srcOf content i, name := n, isNew } : VarId)
    for i in ids do
      if i.isNew then names := names.insert i.name
    out := out.push ({ full, opening := slice content gb ib, ids, tail := slice content ie ge } :
      VarGroup)
  return out

/-- The leading atom of a notation command: its first string literal. -/
def notationAtom (stx : Syntax) : String :=
  match stx.find? (·.isOfKind strLitKind) with
  | some s => (s.isStrLit?).getD ""
  | none => ""

/-- Whether a notation, mixfix or attribute command is `local`: its attribute kind (`attrKind`)
is the `local` keyword. -/
def isLocalKind (attrKind : Syntax) : Bool :=
  attrKind[0].getNumArgs > 0 && attrKind[0][0].isOfKind ``Parser.Term.local

/-- An `attribute [local …] …` command: every attribute instance is `local`. -/
def isLocalAttribute (stx : Syntax) : Bool :=
  let insts := stx[2].getSepArgs
  !insts.isEmpty && insts.all fun a => a.isOfKind ``Parser.Term.attrInstance && isLocalKind a[0]

/-- Split `c₁ in c₂ in … d` into its prefixes and the command `d`. -/
partial def unfoldIn (stx : Syntax) : Array Syntax × Syntax :=
  if stx.isOfKind ``Parser.Command.in then
    let (ps, d) := unfoldIn stx[2]
    (#[stx[0]] ++ ps, d)
  else (#[], stx)

/-- The names of the section variables of a frame stack. -/
def scopeNames (frames : Array Frame) : Std.HashSet Name := Id.run do
  let mut s := {}
  for f in frames do
    for c in f.cmds do
      if let .variable _ gs := c then
        for g in gs do
          for i in g.ids do
            if i.isNew then s := s.insert i.name
  return s

/-- Elaborate a context command of the file as the file does, and record it in the top frame.
Returns `none` for a command that is not a context command. -/
def contextCmd (content : String) (frames : Array Frame) (stx : Syntax) :
    CommandElabM (Option CtxCmd) := do
  let text := srcOf content stx
  let k := stx.getKind
  if k == ``Parser.Command.open then
    elabCommand stx; return some (.open text)
  if k == ``Parser.Command.universe then
    elabCommand stx; return some (.universe text)
  if k == ``Parser.Command.variable then
    let groups ← match varGroups content stx (scopeNames frames) with
      | .ok gs => pure gs
      | .error e => throwError "comparator core: {e}"
    elabCommand stx; return some (.variable text groups)
  if k == ``Parser.Command.include then
    elabCommand stx; return some (.include (stx[1].getArgs.map (·.getId)))
  if k == ``Parser.Command.omit then
    elabCommand stx; return some (.omit text)
  if k == ``Parser.Command.set_option then
    elabCommand stx; return some (.option text)
  if k == ``Parser.Command.attribute then
    if isLocalAttribute stx then
      let env ← getEnv
      let mut consts := #[]
      for i in stx[4].getArgs do
        if i.isIdent then
          if let some c := (← try some <$> liftCoreM (realizeGlobalConstNoOverload i)
              catch _ => pure none) then
            if isLibrary env c then consts := consts.push c
      elabCommand stx; return some (.attribute text consts)
    return none
  if k == ``Parser.Command.notation || k == ``Parser.Command.mixfix then
    if isLocalKind stx[2] then
      elabCommand stx; return some (.notation text (notationAtom stx))
    return none
  return none

/-- Push a frame per component of `n` (Lean opens one scope per component). -/
def pushFrames (frames : Array Frame) (n : Name) (isNamespace : Bool) (mods : String) :
    Array Frame := Id.run do
  let mut out := frames
  if n.isAnonymous then
    return out.push { header := some (mods ++ "section"), endText := "end" }
  for c in n.components, i in [0:n.components.length] do
    let kw := if isNamespace then "namespace "
      else if i == 0 then mods ++ "section " else "section "
    out := out.push {
      namespaceName := if isNamespace then some c else none
      header := some (kw ++ toString c), endText := "end " ++ toString c }
  return out

/-- The library constants of the types of the section variables in scope, in order. -/
def varConsts : CommandElabM (Array (Array Name)) := do
  let env ← getEnv
  runTermElabM fun xs => xs.mapM fun x => do
    return libConsts env (← instantiateMVars (← x.fvarId!.getType))

/-- The frames with the library constants of each new section variable recorded. -/
def withVarConsts (frames : Array Frame) (consts : Array (Array Name)) :
    Except String (Array Frame) := do
  let mut idx := 0
  let mut out := #[]
  for f in frames do
    let mut cmds := #[]
    for c in f.cmds do
      match c with
      | .variable t gs =>
        let mut gs' := #[]
        for g in gs do
          let mut ids := #[]
          for i in g.ids do
            if i.isNew then
              let some cs := consts[idx]? | throw "fewer section variables than written"
              ids := ids.push { i with consts := cs }
              idx := idx + 1
            else ids := ids.push i
          gs' := gs'.push { g with ids }
        cmds := cmds.push (.variable t gs')
      | c => cmds := cmds.push c
    out := out.push { f with cmds }
  unless idx == consts.size do throw "more section variables than written"
  return out

/-- The text of a declaration command, from the start of its line, and for a theorem the text
before the `:=` of its value. -/
def declTexts (content : String) (fileMap : FileMap) (d : Syntax) : String × String := Id.run do
  let some b := d.getPos? | return ("", "")
  let some e := d.getTailPos? | return ("", "")
  let b := fileMap.ofPosition ⟨(fileMap.toPosition b).line, 0⟩
  let text := slice content b e
  let val := d.find? fun s =>
    s.isOfKind ``Parser.Command.declValSimple || s.isOfKind ``Parser.Command.declValEqns ||
      s.isOfKind ``Parser.Command.whereStructInst
  match val.bind (·.getPos?) with
  | some v => return (text, rtrim (slice content b v))
  | none => return (text, text)

/-- The definitions (neither theorems nor auxiliary) of the module declaring `n`, each with the
source line of its range. -/
def moduleDefLines (n : Name) : CommandElabM (Array (Name × Nat)) := do
  let env ← getEnv
  let some i := env.getModuleIdxFor? n | return #[]
  let mut out := #[]
  for c in env.header.moduleData[i.toNat]!.constNames do
    if isAux c then continue
    unless env.find? c matches some (.defnInfo _) do continue
    if let some r ← findDeclarationRanges? c then out := out.push (c, r.range.pos.line)
  return out

/-- Extract the declarations `targets` (name, source line) of one source file: parse it with
Lean's parser, elaborate its context commands in the library's environment, and at each target
record the context in force. Leaves the state as it found it. -/
def extractFile (modName : Name) (path : System.FilePath) (targets : Array (Name × Nat)) :
    CommandElabM (Array (Name × Except String Extracted)) := do
  let defsAt ← match targets[0]? with
    | some (n, _) => moduleDefLines n
    | none => pure #[]
  let content ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext content path.toString
  let (_, mps0, _) ← Parser.parseHeader inputCtx
  let saved ← get
  let opts ← getOptions
  modify fun st => { st with scopes := [{ header := "", opts }], messages := {} }
  try
    withReader (fun ctx => { ctx with fileName := path.toString, fileMap := inputCtx.fileMap })
      (loop modName path content inputCtx mps0 defsAt)
  finally
    set saved
where
  loop (modName : Name) (path : System.FilePath) (content : String)
      (inputCtx : Parser.InputContext)
      (mps0 : Parser.ModuleParserState) (defsAt : Array (Name × Nat)) :
      CommandElabM (Array (Name × Except String Extracted)) := do
    let mut mps := mps0
    let mut frames : Array Frame := #[{}]
    let mut out := #[]
    repeat
      let pmctx ← parserContext
      let (cmd, mps', msgs) := Parser.parseCommand inputCtx pmctx mps {}
      mps := mps'
      if msgs.hasErrors then
        throwError "comparator core: {path}: parse error at byte {mps.pos.byteIdx}"
      if Parser.isTerminalCommand cmd then break
      let some b := cmd.getPos? | continue
      let some e := cmd.getTailPos? | continue
      let l0 := (inputCtx.fileMap.toPosition b).line
      let l1 := (inputCtx.fileMap.toPosition e).line
      let here := targets.filter fun (_, l) => l0 ≤ l && l ≤ l1
      if !here.isEmpty then
        let (prefixes, d) := unfoldIn cmd
        elabText "section"
        let mut pf : Frame := {}
        let mut bad : Option String := none
        for p in prefixes do
          match ← contextCmd content (frames.push pf) p with
          | some c => pf := { pf with cmds := pf.cmds.push c }
          | none => bad := some (srcOf content p)
        let consts ← varConsts
        let all ← match withVarConsts (frames.push pf) consts with
          | .ok fs => pure fs
          | .error err => throwError "comparator core: {path}:{l0}: {err}"
        let (text, statement) := declTexts content inputCtx.fileMap d
        let declared := (defsAt.filter fun (_, l) => l0 ≤ l && l ≤ l1).map (·.1)
        let options := all.foldl (fun acc f => acc ++ f.cmds.filterMap fun
          | .option t => some t
          | _ => none) #[]
        for (n, _) in here do
          if let some p := bad then
            out := out.push (n, .error s!"declared under the unsupported prefix `{p} in`")
          else if let some t := options[0]? then
            out := out.push (n, .error s!"declared under the option `{t}`")
          else
            let namespaces := frames.toList.filterMap (·.namespaceName)
            out := out.push (n, .ok {
              name := n, module := modName, line := l0, frames := all, text, statement
              namespaces, site := l0, siblings := declared.erase n })
        elabText "end"
        continue
      let k := cmd.getKind
      if k == ``Parser.Command.section then
        elabCommand cmd
        let mods := srcOf content cmd[0]
        let mods := if mods.isEmpty then "" else mods ++ " "
        frames := pushFrames frames
          (if cmd[2].getNumArgs > 0 then cmd[2][0].getId else .anonymous) false mods
      else if k == ``Parser.Command.namespace then
        elabCommand cmd
        frames := pushFrames frames cmd[1].getId true ""
      else if k == ``Parser.Command.end then
        elabCommand cmd
        let n := if cmd[1].getNumArgs > 0 then cmd[1][0].getId.components.length else 1
        frames := frames.extract 0 (frames.size - n)
      else if let some c ← contextCmd content frames cmd then
        frames := frames.modify (frames.size - 1) fun f => { f with cmds := f.cmds.push c }
    if let some m := (← get).messages.toList.find? (·.severity == .error) then
      throwError "comparator core: {path}: a context command does not elaborate: \
        {← m.data.toString}"
    return out

/-- Extract the declarations `names`, one pass per source file. -/
def extractAll (names : Array Name) :
    CommandElabM (Std.HashMap Name (Except String Extracted)) := do
  let env ← getEnv
  let mut byFile : Std.HashMap Name (Array (Name × Nat)) := {}
  let mut out := {}
  for n in names do
    let some i := env.getModuleIdxFor? n
      | out := out.insert n (.error "not an imported declaration"); continue
    let some r ← findDeclarationRanges? n
      | out := out.insert n (.error "no source range"); continue
    let m := env.header.moduleNames[i.toNat]!
    byFile := byFile.insert m ((byFile.getD m #[]).push (n, r.range.pos.line))
  for (m, ts) in byFile do
    for (n, r) in ← extractFile m (modToFilePath "." m "lean") ts do
      out := out.insert n r
  for n in names do
    unless out.contains n do out := out.insert n (.error "no declaration command at its range")
  return out

/-! ## Writing a copy -/

/-- What a mirror has declared before a copy: the library constants it can see, and the namespaces
it can open. -/
structure Scope where
  declared : Name → Bool
  namespaces : Std.HashSet Name

/-- The namespaces of the environment's declarations outside the library (prefixes of their
names, internal ones excluded): what `open N` can open in a mirror before any copy. -/
def outsideNamespaces (env : Environment) : Std.HashSet Name := Id.run do
  let mut out : Std.HashSet Name := {}
  for (n, _) in env.constants.map₁.toList do
    if n.isInternal then continue
    if isLibrary env n then continue
    let mut p := n.getPrefix
    while !p.isAnonymous && !out.contains p do
      out := out.insert p
      p := p.getPrefix
  return out

/-- An `open` command as a mirror writes it, in the namespace chain `chain`: each namespace that
resolves there (relative to `chain` or to the root) is kept, the others dropped; `none` when
nothing is left. -/
def openText (namespaces : Std.HashSet Name) (chain : List Name) (text : String) :
    Option String :=
  let words := (text.split Char.isWhitespace).toList.map toString |>.filter (· ≠ "")
  let full := chain.foldl (· ++ ·) Name.anonymous
  let rec prefixes : Name → List Name
    | .anonymous => [.anonymous]
    | n@(.str p _) => n :: prefixes p
    | .num p _ => prefixes p
  let has (w : String) : Bool :=
    let n := (if w.startsWith "_root_." then toString (w.drop "_root_.".length) else w).toName
    if w.startsWith "_root_." then namespaces.contains n
    else (prefixes full).any fun p => namespaces.contains (p ++ n)
  match words with
  | "open" :: "scoped" :: names =>
    let ns := names.filter has
    if ns.isEmpty then none else some ("open scoped " ++ " ".intercalate ns)
  | "open" :: n :: rest =>
    if rest.any (fun w => w.startsWith "(" || w == "hiding" || w == "renaming") then
      if has n then some text else none
    else
      let ns := (n :: rest).filter has
      if ns.isEmpty then none else some ("open " ++ " ".intercalate ns)
  | _ => some text

/-- A command keyword followed by groups, wrapped at 100 characters. -/
def wrap (kw : String) (groups : Array String) : String := Id.run do
  let mut out := kw
  let mut line := kw.length
  for g in groups do
    if g.contains '\n' || line + 1 + g.length > 100 then
      out := out ++ "\n    " ++ g
      line := 4 + g.length
    else
      out := out ++ " " ++ g
      line := line + 1 + g.length
  return out

/-- The text of a copy: an anonymous `section`, the scopes in force at the declaration reopened as
its file opens them, each with the context commands issued in it that the copy keeps (see the
module docstring), the declaration (`body`), and the scopes closed. -/
def renderCopy (x : Extracted) (sc : Scope) (body : String) : Except String String := do
  -- one entry per line of the copy: a scope's header, a kept command, or a notation slot
  let mut items : Array (Option String) := #[some "section"]
  let mut notations : Array (Nat × String × String) := #[]
  let mut dropped : Std.HashSet Name := {}
  let mut anyDropped := false
  let mut namespaces := sc.namespaces
  let mut chain : List Name := []
  for f in x.frames do
    if let some h := f.header then items := items.push (some h)
    if let some c := f.namespaceName then
      chain := chain ++ [c]
      namespaces := namespaces.insert (chain.foldl (· ++ ·) .anonymous)
    for c in f.cmds do
      match c with
      | .open t => items := items.push (openText namespaces chain t)
      | .universe t => items := items.push (some t)
      | .variable t gs =>
        let mut out := #[]
        let mut whole := true
        for g in gs do
          let mut keepIds := #[]
          for i in g.ids do
            let keep := if i.isNew then i.consts.all sc.declared else !dropped.contains i.name
            if !keep && i.isNew then
              dropped := dropped.insert i.name
              anyDropped := true
              let code := codeOnly g.full
              if occurs "Type*" code || occurs "Sort*" code || occurs "Type _" code then
                throw s!"a dropped section variable names a universe: {g.full}"
            keepIds := keepIds.push keep
          if keepIds.all id then out := out.push g.full
          else
            whole := false
            if keepIds.any id then
              let ids := (g.ids.zip keepIds).filterMap fun (i, b) => if b then some i.text else none
              out := out.push (g.opening ++ " ".intercalate ids.toList ++ g.tail)
        if whole then items := items.push (some t)
        else if !out.isEmpty then items := items.push (some (wrap "variable" out))
      | .include ns =>
        let ns := ns.filter (!dropped.contains ·)
        unless ns.isEmpty do
          items := items.push (some ("include " ++ " ".intercalate (ns.map toString).toList))
      | .omit t =>
        if anyDropped then throw s!"`{t}` with a dropped section variable in scope"
        items := items.push (some t)
      | .notation t a =>
        notations := notations.push (items.size, t, a)
        items := items.push none
      | .attribute t cs => items := items.push (if cs.all sc.declared then some t else none)
      | .option t => throw s!"declared under the option `{t}`"
  -- notations: those whose atom occurs in the declaration or in what is kept, to a fixpoint
  let mut texts := #[codeOnly body] ++ items.filterMap (·.map codeOnly)
  let mut used : Std.HashSet Nat := {}
  let mut changed := true
  while changed do
    changed := false
    for (pos, t, a) in notations do
      if !used.contains pos && texts.any (occurs a) then
        used := used.insert pos
        texts := texts.push (codeOnly t)
        changed := true
  for (pos, t, _) in notations do
    if used.contains pos then items := items.set! pos (some t)
  let closing := (x.frames.filterMap fun f => f.header.map fun _ => f.endText).reverse
  let lines := items.filterMap id
  return "\n".intercalate lines.toList ++ "\n\n" ++ body ++ "\n\n" ++
    String.join (closing.toList.map (· ++ "\n")) ++ "end\n"

/-! ## The core -/

/-- The source lines of a declaration and of its statement (through the line ending in `:=`). -/
def sourceLines (n : Name) : CommandElabM (Nat × Nat) := do
  let env ← getEnv
  let some i := env.getModuleIdxFor? n | return (0, 0)
  let some r ← findDeclarationRanges? n | return (0, 0)
  let content ← IO.FS.readFile (modToFilePath "." env.header.moduleNames[i.toNat]! "lean")
  let lines := (content.splitOn "\n").toArray
  let start := withInPrefixes lines (r.range.pos.line - 1)
  let stop := r.range.endPos.line
  let mut stmt := stop - start
  for j in [start:stop] do
    if (rtrim lines[j]!).endsWith ":=" then
      stmt := j + 1 - start
      break
  return (stop - start, stmt)
where
  /-- Extend a range backwards over the `… in` prefixes immediately preceding it. -/
  withInPrefixes (lines : Array String) (start : Nat) : Nat := Id.run do
    let mut s := start
    while s > 0 && (rtrim lines[s - 1]!).endsWith " in" do s := s - 1
    return s

/-- The extraction of a library declaration `n`, failing with its reason. -/
def extractedOf (extracted : Std.HashMap Name (Except String Extracted)) (n : Name) :
    CommandElabM (ConstantInfo × Extracted) := do
  let env ← getEnv
  let some ci := env.find? n | throwError "comparator core: unknown declaration {n}"
  if !isLibrary env n then throwError "comparator core: {n} is not a library declaration"
  if isPrivateName n then
    throwError "comparator core: {n} is private; its name carries its module, so no copy has it"
  match extracted.get? n with
  | some (.ok x) => return (ci, x)
  | some (.error e) => throwError "comparator core: {n}: {e}"
  | none => throwError "comparator core: {n} was not extracted"

/-- The core list: the names under `== definitions` and under `== rows`; `#` comments. -/
def readCore : IO (Array Name × Array Name) := do
  let content ← IO.FS.readFile ((← IO.getEnv "COMPARATOR_CORE_FILE").getD "comparator/core.txt")
  let mut defs := #[]
  let mut rows := #[]
  let mut group := ""
  for raw in content.splitOn "\n" do
    let l := strip raw
    if l.isEmpty || l.startsWith "#" then continue
    if l == "== definitions" || l == "== rows" then group := l
    else if group == "== definitions" then defs := defs.push l.toName
    else if group == "== rows" then rows := rows.push l.toName
    else throw <| IO.userError "comparator core: core.txt starts without a group"
  return (defs, rows)

/-- The library declaration an auxiliary declaration (`X.match_i`) belongs to: the longest proper
prefix of its name that is a library declaration and not itself auxiliary. -/
partial def auxOwner (env : Environment) (c : Name) : Option Name :=
  let p := c.getPrefix
  if p.isAnonymous then none
  else if !isAux p && isLibrary env p then some p
  else auxOwner env p

/-- The library constants a declaration reaches through its type, its value (`withValue`) and the
auxiliary declarations Lean generated for it, stopping at every other library declaration; an
auxiliary definition of another library declaration is that declaration. Also returns the
abstracted proofs (`_proof_i`, auxiliary theorems) met on the way. -/
partial def directDeps (env : Environment) (n : Name) (withValue : Bool) :
    Array Name × Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[n]
  let mut out := #[]
  let mut proofs := #[]
  while h : stack.size > 0 do
    let c := stack.back
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    if c != n && !isAux c then
      out := out.push c
      continue
    if c != n && !(ci matches .thmInfo _) then
      if let some o := auxOwner env c then
        if o != n then
          unless seen.contains o do
            seen := seen.insert o
            out := out.push o
          continue
    if c != n && ci matches .thmInfo _ then proofs := proofs.push c
    let mut used := ci.type.getUsedConstants
    if c != n || withValue then
      if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
    if let .inductInfo iv := ci then
      for k in iv.ctors do
        if let some kc := env.find? k then used := used ++ kc.type.getUsedConstants
    for u in used do
      if isLibrary env u && !seen.contains u then stack := stack.push u
  return (out, proofs)

/-- The trusted base of a statement: the library definitions and theorem statements reachable
from its type through types, definition values and auxiliary declarations, stopping at theorems.
Returns `(definitions, theorems)`. -/
def kernel (env : Environment) (stmt : Name) : Array Name × Array Name := Id.run do
  let some ci := env.find? stmt | return (#[], #[])
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := libConsts env ci.type
  let mut defs := #[]
  let mut thms := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci' := env.find? n | continue
    let mut used := ci'.type.getUsedConstants
    match ci' with
    | .thmInfo v =>
      if isAux n then used := used ++ v.value.getUsedConstants
      else thms := thms.push n
    | .defnInfo v =>
      used := used ++ v.value.getUsedConstants
      if !isAux n then defs := defs.push n
    | _ => pure ()
    for u in used do
      if isLibrary env u && !seen.contains u then stack := stack.push u
  return (defs, thms)

/-- The modules the modules `ms` import, transitively, themselves included. -/
partial def importClosure (env : Environment) (ms : Array Name) : Std.HashSet Name := Id.run do
  let idx : Std.HashMap Name Nat := env.header.moduleNames.foldl (init := {}) fun acc n =>
    acc.insert n acc.size
  let mut seen : Std.HashSet Name := {}
  let mut stack := ms
  while h : stack.size > 0 do
    let c := stack.back
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some i := idx.get? c then
      for imp in env.header.moduleData[i]!.imports do
        stack := stack.push imp.module
  return seen

/-- The mirror of a library module: `PseudoRiemannian.A.B` is `comparator.Challenge.A.B`. -/
def mirrorOf (m : Name) : Name :=
  m.replacePrefix `PseudoRiemannian `comparator.Challenge

/-- The leading copyright comment of a source file (everything before `module`). -/
def copyrightOf (content : String) : String :=
  match content.splitOn "\nmodule\n" with
  | head :: _ :: _ => if head.startsWith "/-" then head ++ "\n" else ""
  | _ => ""

elab "#comparator_core" : command => do
  let some outDir ← IO.getEnv "COMPARATOR_CORE_OUT"
    | throwError "comparator core: set COMPARATOR_CORE_OUT to an output directory"
  let env ← getEnv
  let (defs, rows) ← readCore
  let listed : Std.HashSet Name := (defs ++ rows).foldl (·.insert ·) {}
  let extracted ← extractAll (defs ++ rows)
  let mut xs : Array (ConstantInfo × Extracted) := #[]
  for n in defs ++ rows do xs := xs.push (← extractedOf extracted n)
  -- kinds, closure and abstracted proofs
  let mut proofs : Array Name := #[]
  for (ci, x) in xs do
    let isRow := rows.contains x.name
    if isRow && !(ci matches .thmInfo _) then
      throwError "comparator core: row {x.name} is not a theorem"
    if !isRow && !(ci matches .defnInfo _) && !(ci matches .inductInfo _) then
      throwError "comparator core: {x.name} is neither a definition nor a structure, class or \
        inductive type"
    -- what the command of a listed structure, class or inductive type declares with it
    let generated (u : Name) : Bool := Id.run do
      let mut q := u.getPrefix
      while !q.isAnonymous do
        if listed.contains q && env.find? q matches some (.inductInfo _) then return true
        q := q.getPrefix
      return false
    for s in x.siblings do
      unless listed.contains s || generated s do
        logError m!"comparator core: the command declaring {x.name} also declares {s}; list it"
    let (deps, ps) := directDeps env x.name (!isRow)
    for p in ps do
      unless proofs.contains p do proofs := proofs.push p
    for u in deps do
      unless listed.contains u || generated u do
        logError m!"comparator core: {x.name} uses {u}, which core.txt does not list"
  -- mirrors, in the library's module order, declarations in source order
  let modIdx : Std.HashMap Name Nat := env.header.moduleNames.foldl (init := {}) fun acc n =>
    acc.insert n acc.size
  let mods := (xs.foldl (fun (acc : Array Name) (_, x) =>
    if acc.contains x.module then acc else acc.push x.module) #[]).qsort fun a b =>
      modIdx.getD a 0 < modIdx.getD b 0
  let mirrored : Std.HashSet Name := mods.foldl (·.insert ·) {}
  let outside0 := outsideNamespaces env
  let mut files := #[]
  for m in mods do
    let closure := importClosure env #[m]
    let mut outside : Std.HashSet Name := {}
    for l in closure do
      unless l.getRoot == `PseudoRiemannian do continue
      let some i := modIdx.get? l | continue
      for imp in env.header.moduleData[i]!.imports do
        unless imp.module.getRoot == `PseudoRiemannian || imp.module.getRoot == `Init do
          outside := outside.insert imp.module
    let sortNames (a : Array Name) : Array Name := a.qsort (·.toString < ·.toString)
    let mirrors := sortNames (closure.toArray.filter fun l => l != m && mirrored.contains l)
    let here := (xs.filter fun (_, x) => x.module == m).qsort fun a b => a.2.line < b.2.line
    let visible (c : Name) : Bool :=
      listed.contains c && match env.getModuleIdxFor? c with
        | some i => closure.contains env.header.moduleNames[i.toNat]!
        | none => false
    let source ← IO.FS.readFile (modToFilePath "." m "lean")
    let mut text := copyrightOf source ++ "module\n\n" ++
      String.join ((mirrors.map mirrorOf ++ sortNames outside.toArray).toList.map
        (s!"public import {·}\n")) ++
      s!"\n/-!\n# The certified core of `{m}`\n\nThe definitions and certified statements of \
        this library module, each with the context\nit is declared in, extracted by \
        `scripts/comparator_core.lean`. Generated: regenerate, never edit.\n-/\n"
    let mut namespaces := outside0
    let mut written : Std.HashSet Nat := {}
    for (_, x) in here do
      if written.contains x.site then continue
      written := written.insert x.site
      let line := x.line
      let declared (c : Name) : Bool := visible c && (match env.getModuleIdxFor? c with
        | some i => env.header.moduleNames[i.toNat]! != m
        | none => false) || (here.any fun (_, y) => y.name == c && y.line < line)
      let body := if rows.contains x.name then x.statement ++ " :=\n  sorry" else x.text
      match renderCopy x { declared, namespaces } body with
      | .ok t => text := text ++ "\n" ++ t
      | .error e => logError m!"comparator core: {x.name}: {e}"
      for n in #[x.name] ++ x.siblings do
        let mut q := n.getPrefix
        while !q.isAnonymous do
          namespaces := namespaces.insert q
          q := q.getPrefix
    let rel := (mirrorOf m).components.drop 1 |>.map toString
    let path := "/".intercalate rel ++ ".lean"
    IO.FS.createDirAll (System.FilePath.mk s!"{outDir}/{path}").parent.get!
    IO.FS.writeFile s!"{outDir}/{path}" text
    files := files.push path
  IO.FS.writeFile s!"{outDir}/mirrors.txt" <| String.join <| files.toList.map (· ++ "\n")
  IO.FS.writeFile s!"{outDir}/imports.lean" <| String.join <|
    (mods.map mirrorOf).toList.map (s!"public import {·}\n")
  let rowMods := (rows.foldl (fun (acc : Array Name) r => match env.getModuleIdxFor? r with
    | some i => let m := env.header.moduleNames[i.toNat]!
      if acc.contains m then acc else acc.push m
    | none => acc) #[]).qsort (·.toString < ·.toString)
  IO.FS.writeFile s!"{outDir}/solution.lean" <| String.join <|
    rowMods.toList.map (s!"import {·}\n")
  IO.FS.writeFile s!"{outDir}/theorems.txt" <| String.join <|
    (rows ++ proofs).toList.map (s!"{·}\n")
  -- census
  let mut census := "# comparator kernel census. For each row: the library definitions and \
    theorem\n# statements its statement reaches (through types, definition values and Lean's\n\
    # auxiliary declarations, stopping at theorems), with the source lines of the definitions\n\
    # and of the statements. Regenerated by scripts/comparator_core.lean; the check fails if a\n\
    # row grew. A row may grow only in a commit that says why.\n\
    # theorem\tdefinitions\tdefinition_lines\tstatements\tstatement_lines\n"
  for s in rows do
    let (ds, ts) := kernel env s
    let mut dl : Nat := 0
    let mut tl : Nat := 0
    for n in ds do dl := dl + (← sourceLines n).1
    for n in ts do tl := tl + (← sourceLines n).2
    census := census ++ s!"{s}\t{ds.size}\t{dl}\t{ts.size}\t{tl}\n"
  IO.FS.writeFile s!"{outDir}/kernel.txt" census
  logInfo m!"comparator core: {defs.size} definitions and {rows.size} rows in {mods.size} \
    mirror modules, {proofs.size} abstracted proofs"

end ComparatorCore

#comparator_core
