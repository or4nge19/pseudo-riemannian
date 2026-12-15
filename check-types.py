#!/usr/bin/env python3
"""Audit the standalone pseudo-Riemannian library and its regression modules.

Without flags, run the source, import, theorem and compiled-test checks after
`lake build --wfail PseudoRiemannian tests`. The three checks can also run individually.

The source scan follows imports, including files outside the library root. The compiled
environment must cover every library module. The library must import together with Mathlib: the
joint-import test `tests/JointImport.lean` imports both, so a declaration that redeclares a
Mathlib name fails `lake build tests`, and no other source imports the umbrella `Mathlib`. Lean
checks the transitive axiom dependencies of every library declaration. The import check also rejects
project-private dependencies of the Penrose statements copied into the standalone challenge.
Test files are read separately because they can introduce local fixtures
under the same declaration name. The source scanner ignores comments and literals and scans
Lean expressions embedded in interpolated strings.

`--census` measures the compiled library together with Mathlib (`CENSUS`) and ratchets it against
`scripts/census-baseline.json`: (a) theorems with equal statements, in the library or in Mathlib;
(b) wrappers; (c) deprecated and (d) private declarations; (g) imports of `ToMathlib/Geometry` by
the layers below it (`LOWER_LAYERS`). It fails on each new entry, even after removals. Wrappers
are ordered pairs of names. Private and deprecated declarations are keyed by name. The full
report, with (e) the API counts per definition and (f) the counts per directory, is
`.lake/census.json`. `--census --update-baseline` rewrites the baseline: use it only when a PR
removes entries, never to admit new ones. It refuses a new entry that no exception lists.

`scripts/census-exceptions.json` lists reviewed exceptions, after Mathlib's `scripts/nolints.json`:
`{"set", "entry", "reason"}`, the entry as the baseline or the report prints it (a declaration name
for (c) and (d)). An exception is a reviewed claim that the entry is the right design, for example
a deliberate abbreviation that fixes arguments every consumer repeats; the PR that adds it must
justify it. `--census` passes a new entry only if an exception with a non-empty reason lists it,
and prints every exception it uses; the baseline records debt only, never an excepted entry.
"""

from __future__ import annotations

import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
HOST_ROOTS = ["Mathlib", "Init", "Lean", "Std", "Batteries", "Aesop", "Qq", "Plausible",
              "ProofWidgets", "ImportGraph", "LeanSearchClient", "Lake"]
# The joint-import test and its exact imports: Mathlib, then the library. It is the only source
# that may import the umbrella `Mathlib`; every other module imports what it uses.
JOINT_IMPORT = "tests.JointImport"
JOINT_IMPORTS = ["Mathlib", "PseudoRiemannian"]
FORBIDDEN = {"Mathlib"}
# Open targets: the library `OpenTargets` and anything named like it; imported by nothing else.
OPEN_TARGETS = "OpenTargets"
# The only warning `lake build OpenTargets` may print, in an open-target file only; the manifest's
# count of targets; the status a target's docstring begins with.
SORRY_WARNING = re.compile(
    r"warning: OpenTargets(?:/[^:]+)?\.lean:\d+:\d+: declaration uses `sorry`")
TARGET_COUNT = re.compile(r"number of open targets:\s*(\d+)")
OPEN_STATUS = re.compile(r"\s*(?:\*\*Open[.:]\*\*|\*\*Open\*\*[.:]|Open[.:])(?:\s|$)")
# Modules of the Lean toolchain, absent from the source index and unable to import a package.
TOOLCHAIN_ROOTS = {"Init", "Lean", "Std", "Lake"}
# A header token: a keyword or a module name, whose components are plain (no `.`, `-`, `/`,
# whitespace) or `«…»`-quoted.
HEADER_WORD = re.compile(r"(?:«[^»]*»|[^\s.«/-]+)(?:\.(?:«[^»]*»|[^\s.«/-]+))*")


def keyword(word: str) -> re.Pattern[str]:
    """`word` as a code token: not inside an identifier (`axiom_free`, `h.axiom`, `axioms`)."""
    return re.compile(rf"(?<![\w.'!?]){re.escape(word)}(?![\w'!?])")


# The tokens no repo source may contain as code: the owner's bans, with
# `decide +native`, the other spelling of `native_decide`; and `interpolatedStr`, so that
# `INTERPOLATED` lists every interpolating syntax a source can use.
BANNED = {word: keyword(word) for word in ("axiom", "set_option", "native_decide",
                                           "interpolatedStr")}
BANNED["decide +native"] = re.compile(r"(?<![\w.'!?])\+native(?![\w'!?])")
AXIOM_KEYWORD = BANNED["axiom"]
# What no `OpenTargets` source may contain as code either: `example` states a target without a
# name, and the meta commands and option setters could declare an unlabelled theorem or change an
# option (`autoImplicit`) with no `set_option` token.
OPEN_TARGET_BANNED = {word: keyword(word) for word in (
    "example", "run_cmd", "run_elab", "run_meta", "#eval", "#eval!", "modifyScope", "withOptions",
    "setOption")}
CHAR_LITERAL = re.compile(r"'(?:\\(?:u\{[0-9a-fA-F]+\}|x[0-9a-fA-F]{2}|.)|[^\\'\n])'")
# Where a comment, a string or character literal or a `«…»` identifier may start (with the
# braces of an interpolation inside one), and the ends.
SKIPPED_START = re.compile(r'--|/-|"|r#*"|\'|«')
SKIPPED_OR_BRACE = re.compile(r'--|/-|"|r#*"|\'|«|\{|\}')
BLOCK_COMMENT = re.compile(r"/-|-/")
STRING_END = re.compile(r'(?:[^"\\]|\\.)*"', re.S)
# The syntax before a string literal that makes it interpolated (`"…{term}…"`): every syntax of
# Lean core, Lake and the dependencies that takes `interpolatedStr` (a repo source may declare
# none). It is matched on the code before the literal, comments blanked, so a comment may separate
# them and a keyword inside a comment does not count. The `…At` forms take a term first
# (`throwErrorAt ref "…"`), which `strip_term` removes, brackets balanced.
INTERPOLATED = re.compile(
    r"(?<![\w.'!?])(?:[smfv]!|println!|dbg_trace|throwError|throwPRError|sql!|exec!|query!"
    r"|reportIssue!|reportDbgIssue!|reportEMatchIssue!"
    r"|(?:trace|trace_goal|Macro\.trace|aesop_trace!|aesop_trace)\[[^\]\n]*\]"
    r"|(?:throwNamedError|logNamedError|logNamedWarning)\s+[^\s\"()]+)\s*\Z")
INTERPOLATED_AT = re.compile(r"(?<![\w.'!?])throwErrorAt\s*\Z")
INTERPOLATED_NAMED_AT = re.compile(
    r"(?<![\w.'!?])(?:throwNamedErrorAt|logNamedErrorAt|logNamedWarningAt)\s*\Z")
CLOSING = {")": "(", "]": "[", "}": "{", "⟩": "⟨"}
ATOM_END = re.compile(r"[^\s\"()\[\]{}⟨⟩]+\Z")


def module_name(parts: list[str] | tuple[str, ...]) -> str:
    """Canonical module name; preserve dots inside a single identifier component."""
    return ".".join(f"«{p}»" if "." in p else p for p in parts)


def header_imports(text: str) -> list[str]:
    """The modules a Lean source imports, read as Lean's header parser reads
    `[module] [prelude] ([public] [meta] import [all] <name>)*`. Between any two tokens it skips
    whitespace, `--` line comments and nested `/- … -/` block comments (so `import /- -/ X`
    imports `X`); `/--` and `/-!` are doc-comment tokens, so they end the header, as does any
    other token."""

    def skip(pos: int) -> int:
        while pos < len(text):
            if text[pos].isspace():
                pos += 1
            elif text.startswith("--", pos):
                pos = len(text) if (end := text.find("\n", pos)) < 0 else end
            elif text.startswith("/-", pos) and text[pos + 2:pos + 3] not in ("-", "!"):
                depth, pos = 1, pos + 2
                while depth and pos < len(text):
                    step = text[pos:pos + 2]
                    depth += 1 if step == "/-" else -1 if step == "-/" else 0
                    pos += 2 if step in ("/-", "-/") else 1
            else:
                return pos
        return pos

    def token(pos: int) -> tuple[str | None, int]:
        """The next token after `pos` (or `None`), and the position after it."""
        m = HEADER_WORD.match(text, start := skip(pos))
        return (m.group(), m.end()) if m else (None, start)

    out, (word, pos) = [], token(0)
    for keyword in ("module", "prelude"):
        if word == keyword:
            word, pos = token(pos)
    while True:
        for keyword in ("public", "meta"):
            if word == keyword:
                word, pos = token(pos)
        if word != "import":
            return out
        word, pos = token(pos)
        if word == "all":
            word, pos = token(pos)
        if word is None:
            return out
        parts = re.findall(r"«([^»]*)»|([^.«]+)", word)
        out.append(module_name([quoted or plain for quoted, plain in parts]))
        word, pos = token(pos)


def scan_code(text: str, pos: int, in_braces: bool) -> tuple[int | None, list[tuple[int, int]]]:
    """Read code from `pos`: the end (the `}` closing an interpolation if `in_braces`, else the end
    of `text`; `None` if that `}` is missing), and the spans of comments, literals and `«…»`
    identifiers."""
    blanks: list[tuple[int, int]] = []
    depth, n = 0, len(text)
    while (m := (SKIPPED_OR_BRACE if in_braces else SKIPPED_START).search(text, pos)):
        start, token = m.start(), m.group()
        after_identifier = start > 0 and (text[start - 1].isalnum() or text[start - 1] in "_'!?.")
        if token in ("{", "}"):
            if token == "}" and not depth:
                return start, blanks
            depth += 1 if token == "{" else -1
            pos = start + 1
            continue
        if token == "--":
            end = n if (end := text.find("\n", start)) < 0 else end
        elif token == "/-":
            nested, end = 1, start + 2
            while nested and (step := BLOCK_COMMENT.search(text, end)):
                nested += 1 if step.group() == "/-" else -1
                end = step.end()
            end = end if not nested else n
        elif token == '"':
            end, spans = string_literal(text, start, blanks)
            blanks += spans
            pos = end
            continue
        elif token.startswith("r"):
            if after_identifier:
                pos = start + 1
                continue
            close = '"' + token[1:-1]
            end = n if (end := text.find(close, m.end())) < 0 else end + len(close)
        elif token == "'":
            if after_identifier or not (char := CHAR_LITERAL.match(text, start)):
                pos = start + 1
                continue
            end = char.end()
        else:  # «
            end = n if (end := text.find("»", start)) < 0 else end + 1
        blanks.append((start, end))
        pos = end
    return (None if in_braces else n), blanks


def interpolated_literal(text: str, start: int) -> tuple[int | None, list[tuple[int, int]]]:
    """`text[start] == '"'` read as Lean's `interpolatedStr` reads it: the end (`None` if the
    literal or an interpolation is unterminated) and the spans of its text; the code of each
    `{term}` is scanned as code."""
    blanks: list[tuple[int, int]] = []
    pos, part = start + 1, start
    while pos < len(text):
        c = text[pos]
        if c == '"':
            blanks.append((part, pos + 1))
            return pos + 1, blanks
        if c == "\\":
            pos += 2
        elif c == "{":
            blanks.append((part, pos + 1))
            close, spans = scan_code(text, pos + 1, True)
            if close is None:
                return None, blanks
            blanks += spans
            part, pos = close, close + 1
        else:
            pos += 1
    return None, blanks


def strip_term(code: str) -> str | None:
    """`code` without its last term of maximal precedence (`stx`, `stx[0]`, `(f (g x))`,
    `⟨a, b⟩`), brackets balanced at any depth; `None` if it does not end in one."""
    code, start = code.rstrip(), None
    while code and not code[-1].isspace():
        if code[-1] in CLOSING:
            depth, i = 0, len(code) - 1
            while i >= 0:
                if code[i] in CLOSING:
                    depth += 1
                elif code[i] in CLOSING.values():
                    depth -= 1
                    if not depth:
                        break
                i -= 1
            if i < 0:
                return None
            code, start = code[:i], i
        elif (atom := ATOM_END.search(code)):
            code, start = code[:atom.start()], atom.start()
        else:
            return None
    return None if start is None else code


def interpolating(code: str) -> bool:
    """Whether `code`, the code before a string literal (comments and literals blanked), ends in an
    interpolating syntax (`INTERPOLATED`)."""
    if INTERPOLATED.search(code):
        return True
    term = strip_term(code)
    if term is not None and INTERPOLATED_AT.search(term):
        return True
    named = ATOM_END.search(code.rstrip())
    term = strip_term(code.rstrip()[:named.start()]) if named else None
    return term is not None and INTERPOLATED_NAMED_AT.search(term) is not None


def string_literal(text: str, start: int, blanks: list[tuple[int, int]]
                   ) -> tuple[int, list[tuple[int, int]]]:
    """The string literal at `text[start] == '"'`: its end and its blanked spans. After an
    interpolating syntax it is read as Lean reads `s!"…"`, otherwise plain. `blanks` are the spans
    blanked so far in the same code, which the prefix is matched without."""
    lo = max(0, start - 400)
    before = list(text[lo:start])
    for a, b in reversed(blanks):
        if b <= lo:
            break
        for i in range(max(a, lo), min(b, start)):
            before[i - lo] = " "
    if interpolating("".join(before)):
        end, spans = interpolated_literal(text, start)
        if end is not None:
            return end, spans
    plain = STRING_END.match(text, start + 1)
    end = plain.end() if plain else len(text)
    return end, [(start, end)]


def code_only(text: str) -> str:
    """`text` with comments (nested; doc comments included), string and character literals and
    `«…»` identifiers blanked to spaces, newlines kept, so a keyword search sees only code; the
    code inside an interpolation `{…}` is kept."""
    out = list(text)
    for start, end in scan_code(text, 0, False)[1]:
        for i in range(start, end):
            if out[i] != "\n":
                out[i] = " "
    return "".join(out)


def keyword_lines(text: str, pattern: re.Pattern[str]) -> list[int]:
    """The lines of `text` on which `pattern` matches code."""
    code = code_only(text)
    return [code.count("\n", 0, m.start()) + 1 for m in pattern.finditer(code)]


def axiom_lines(text: str) -> list[int]:
    """The lines of `text` on which the keyword `axiom` occurs as code."""
    return keyword_lines(text, AXIOM_KEYWORD)


def banned_tokens(text: str) -> list[str]:
    """Each banned keyword in the code of `text`, as `line: `word``, in order."""
    code = code_only(text)
    return [f"{line}: `{word}`" for line, word in sorted(
        (code.count("\n", 0, m.start()) + 1, word)
        for word, pattern in BANNED.items() for m in pattern.finditer(code))]


MODULES = r"""
import MODULE
open Lean

#eval show CoreM Unit from do
  for m in (← getEnv).header.moduleNames do IO.println s!"IMPORTED {m}"
"""

# Every axiom declared outside the host modules, with its module: an axiom generated by a macro or
# an elaborator has no `axiom` keyword in the source. And every constant there whose type or value
# contains `sorry`: `--wfail` sees only the warning, which an elaborator can turn off
# (`warn.sorry`) with no `set_option` token. Every use of `sorry` sits in some constant.
DECLARED_AXIOMS = r"""
#eval show CoreM Unit from do
  let env ← getEnv
  let hostRoots : List Name := HOST_ROOTS
  for h : i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless hostRoots.contains m.getRoot do
      for ci in env.header.moduleData[i]!.constants do
        if ci matches .axiomInfo _ then IO.println s!"AXIOM {m} {ci.name}"
        if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
          IO.println s!"SORRY {m} {ci.name}"
"""

# Imported opaque proofs need not have a theorem tag. Audit every constant in the
# library, including the types of data and generated declarations.
TRANSITIVE_AXIOMS = r"""
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for h : i in [:env.header.moduleNames.size] do
    if env.header.moduleNames[i].getRoot == `PseudoRiemannian then
      for ci in env.header.moduleData[i]!.constants do
        for dep in ← collectAxioms ci.name do
          unless allowed.contains dep do
            throwError "{ci.name} depends on {dep}"
        count := count + 1
  if count == 0 then throwError "expected library declarations"
  IO.println s!"Checked transitive axioms of {count} library declarations"
"""

# Run without a module header so the walk can see opaque values in imported declarations.
# A standalone statement can reuse Mathlib names, but a project-private name encodes its
# original module. Start at the theorem type alone, then follow both types and values.
PENROSE_STATEMENTS = r"""
run_cmd do
  let env ← getEnv
  let hostRoots : List Name := HOST_ROOTS
  for root in [``PseudoRiemannian.TimeOrientation.penrose,
      ``PseudoRiemannian.TimeOrientation.penrose_of_not_isProperTimeFunction,
      ``PseudoRiemannian.TimeOrientation.exists_futureNullNormal_notMem_expDomain,
      ``PseudoRiemannian.TimeOrientation.penrose_quantitative,
      ``PseudoRiemannian.TimeOrientation.exists_futureNullNormal_generating_frontier,
      ``PseudoRiemannian.TimeOrientation.exists_futureNullNormal_generating_frontier_of_integral_ricci_ge,
      ``PseudoRiemannian.TimeOrientation.exists_futureNullNormal_generating_frontier_of_nullEnergy,
      ``PseudoRiemannian.TimeOrientation.penrose_of_integral_ricci_gt,
      ``PseudoRiemannian.TimeOrientation.penrose_of_nullEnergy,
      ``PseudoRiemannian.TimeOrientation.penrose_of_eventually_le_integral_ricci,
      ``PseudoRiemannian.affine_time_le_of_integral_ricci_ge] do
    let some (.thmInfo theoremInfo) := env.find? root | throwError "expected theorem {root}"
    let mut pending := theoremInfo.type.getUsedConstants
    let mut seen : Std.HashSet Name := {}
    while h : 0 < pending.size do
      let n := pending.back
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some i := env.getModuleIdxFor? n | throwError "unknown origin of {n}"
      if hostRoots.contains env.header.moduleNames[i.toNat]!.getRoot then continue
      if isPrivateName n then throwError "statement of {root} reaches private declaration {n}"
      let some c := env.find? n | throwError "missing declaration {n}"
      for dep in c.getUsedConstantsAsSet do pending := pending.push dep
      match c with
      | .inductInfo val => pending := pending ++ val.all.toArray
      | .recInfo val => for rule in val.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
"""

# The exact-statement check of `OpenTargets`. A non-module file sees every constant of the modules
# it imports, module-private ones included (as `_private.…` names), and every theorem's value.
OPEN_TARGETS_CHECK = r"""
import Lean
IMPORTS
open Lean Meta

def hostRoots : List Name := HOST_ROOTS
def allowedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice, ``sorryAx]

def openTarget (m : Name) : Bool := (m.getRoot.toString (escape := false)).startsWith "OpenTargets"

def inOpenTargets (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i => openTarget env.header.moduleNames[i.toNat]!

def trusted (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some idx => !(hostRoots.contains (env.header.moduleNames[idx.toNat]!.getRoot))

def kind : ConstantInfo → String
  | .defnInfo _ => "a definition" | .thmInfo _ => "a theorem" | .axiomInfo _ => "an axiom"
  | .opaqueInfo _ => "an opaque constant" | .inductInfo _ => "an inductive type"
  | .ctorInfo _ => "a constructor" | .recInfo _ => "a recursor" | .quotInfo _ => "a quotient"

/-- The first non-host constant reachable from `e` whose type or value contains `sorry`, through
types, definition values, constructors and the values of `OpenTargets` theorems: Lean moves a
proof inside a statement (`⟨5, by sorry⟩`) into an auxiliary theorem `<target>._proof_N`, and a
statement may mention another target. Library theorems are not followed: the `SORRY` lines below
reject any library constant with `sorry` in its type or value. -/
def sorryThrough (env : Environment) (e : Expr) : Option Name := Id.run do
  let mut todo := e.getUsedConstants.filter (trusted env)
  let mut seen : NameSet := {}
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    if ci.type.hasSorry then return some c
    let mut deps := ci.type.getUsedConstants
    match ci with
    | .defnInfo d =>
      if d.value.hasSorry then return some c
      deps := deps ++ d.value.getUsedConstants
    | .thmInfo t =>
      if inOpenTargets env c then
        if t.value.hasSorry then return some c
        deps := deps ++ t.value.getUsedConstants
    | .inductInfo i => deps := deps ++ i.ctors.toArray
    | _ => pure ()
    todo := todo ++ deps.filter (trusted env)
  return none

/-- The constant an auxiliary name belongs to: its longest prefix with no internal component
(`legit._proof_1` and `legit.match_1.eq_1` belong to `legit`). -/
def owner : Name → Name
  | n@(.str p _) => if n.isInternalDetail then owner p else n
  | .num p _ => owner p
  | .anonymous => .anonymous

#eval show MetaM Unit from do
  let env ← getEnv
  for m in env.header.moduleNames do IO.println s!"IMPORTED {m}"
  -- The constants of `OpenTargets`; those with a source position (written by hand); the constants
  -- that these mention; and every library constant with `sorry` in its type or value.
  let mut mine : Array (Name × ConstantInfo) := #[]
  let mut ranged : NameSet := {}
  let mut used : NameSet := {}
  for h : i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless openTarget m do
      unless hostRoots.contains m.getRoot do
        for ci in env.header.moduleData[i]!.constants do
          if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
            IO.println s!"SORRY {m} {ci.name}"
      continue
    for e in instanceExtension.ext.getModuleEntries env i do
      let (scope, inst) := match e with
        | .global inst => ("an instance", inst)
        | .scoped ns inst => (s!"a scoped instance (namespace {ns})", inst)
      let n := inst.globalName?.getD `anonymous
      IO.println s!"BAD {n} ({m}): {scope}; OpenTargets holds theorems only"
    for ci in env.header.moduleData[i]!.constants do
      mine := mine.push (m, ci)
      if (← findDeclarationRanges? ci.name).isSome then
        ranged := ranged.insert ci.name
        let value := (ci.value? (allowOpaque := true)).getD (.sort .zero)
        for c in ci.type.getUsedConstants ++ value.getUsedConstants do
          unless c == ci.name do used := used.insert c
  let mut targets := 0
  for (m, ci) in mine do
    let n := ci.name
    let bad := fun (why : String) => IO.println s!"BAD {n} ({m}): {why}"
    let isThm := ci matches .thmInfo _
    let value := (ci.value? (allowOpaque := true)).getD (.sort .zero)
    -- Lean's auxiliaries (`<target>._proof_N`, matchers): an internal name, no source position, a
    -- theorem of `OpenTargets` written by hand as owner, and either mentioned by a constant
    -- written by hand or `sorry`-free. Anything else, `addDecl`'s included, is a target.
    let user := privateToUserName n
    let ownerTarget := match env.find? (owner user) with
      | some (.thmInfo _) => inOpenTargets env (owner user) && ranged.contains (owner user)
      | _ => false
    let auxiliary := user.isInternalDetail && !ranged.contains n && ownerTarget &&
      (used.contains n || (!value.hasSorry && (sorryThrough env value).isNone))
    if isPrivateName n && !auxiliary then bad "private; a target is public"
    if ci matches .axiomInfo _ then bad "an axiom; no `axiom` anywhere"
    else if isInstanceCore env n then bad "an instance; OpenTargets holds theorems only"
    else if !isThm && !isMatcherCore env n then
      bad s!"{kind ci}; OpenTargets holds theorems only, vocabulary goes in the library"
    unless isThm do continue
    if ci.type.hasSorry then bad "`sorry` in its statement"
    else if let some c := sorryThrough env ci.type then
      bad s!"its statement depends on `sorry` through {c}"
    for a in ← collectAxioms n do
      unless allowedAxioms.contains a do bad s!"depends on the axiom {a}"
    if auxiliary then continue
    targets := targets + 1
    let doc := match ← findDocString? env n with | some d => Json.str d | none => Json.null
    IO.println s!"TARGET {(Json.arr #[Json.str n.toString, doc]).compress}"
  IO.println s!"CHECKED {targets}"
"""

# The axioms that the compiled test modules declare, read from their `.olean` files without
# importing them (the tests need not be importable together). A `module` file's `.olean` is in three
# parts; only the last, `.olean.private`, holds every constant as declared (the exported parts show
# an unexposed definition as an axiom).
TEST_AXIOMS = r"""
import Lean
open Lean

#eval show IO Unit from do
  let files : List (String × String) := FILES
  for (m, f) in files do
    let f : System.FilePath := f
    let parts := if ← (f.addExtension "private").pathExists then
      #[f, f.addExtension "server", f.addExtension "private"] else #[f]
    let some (data, _) := (← readModuleDataParts parts).back? | continue
    for ci in data.constants do
      if ci matches .axiomInfo _ then IO.println s!"AXIOM {m} {ci.name}"
      if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
        IO.println s!"SORRY {m} {ci.name}"
    IO.println s!"READ {m}"
"""

# The census (`--census`), on the library imported together with Mathlib as in the joint-import
# test. Every library constant written in the source (with a declaration range, not one of Lean's
# auxiliaries) is classified (`kindOf`) and counted per module (`COUNT`). Printed: (a) `DUPLICATE`
# pairs of library theorems, and `HOST` library theorems with a Mathlib constant, whose statements
# are equal (`==`: binder names and binder info ignored) after renaming universe parameters in
# order of occurrence; nothing is unfolded or reduced, the statements are bucketed by hash and the
# Mathlib ones prefiltered by `skeleton`; (b) `WRAPPER` definitions (`wrapped?`); (c) `DEPRECATED`
# and (d) `PRIVATE` declarations (local notations excluded); (e) per definition (`DEF`), the library
# statements that mention it, the `@[simp]` theorems headed by it, and for a data structure whether
# an `@[ext]` theorem is about it; (g) per library module, its library imports (`HEADER`).
CENSUS = r"""
IMPORTS
open Lean Meta

def hostRoots : List Name := HOST_ROOTS
def libraryRoot : Name := `PseudoRiemannian

/-- Lean's auxiliary constants, and anything under one: matchers, recursors, `_proof_N`, and the
reserved names (equation, congruence and injectivity lemmas) that Lean realizes in any module. -/
def auxiliary (env : Environment) (n : Name) : Bool :=
  internal (privateToUserName n) || isReservedName env n || isAuxRecursor env n ||
    isNoConfusion env n || isMatcherCore env n
where
  internal : Name → Bool
    | n@(.str p _) => n.isInternalDetail || internal p
    | .num .. => true
    | .anonymous => false

/-- `t` with its universe parameters renamed `u_1, u_2, …` in order of first occurrence. -/
def canonical (t : Expr) : Expr :=
  let ps := (collectLevelParams {} t).params.toList
  t.instantiateLevelParams ps (ps.mapIdx fun i _ => .param (.mkSimple s!"u_{i + 1}"))

/-- A key invariant under binder names, binder info and universe names, which prefilters the host
constants: the approximate depth, the number of leading `∀`, the head of the conclusion. -/
def skeleton (t : Expr) : UInt32 × Nat × Name := Id.run do
  let mut e := t
  let mut n := 0
  while e.isForall do
    e := e.bindingBody!
    n := n + 1
  return (t.approxDepth, n, e.getAppFn.constName?.getD .anonymous)

/-- The line of `n`, or of the declaration that generated it. -/
def lineOf (n : Name) : MetaM Nat := do
  for c in [n, n.getPrefix] do
    if let some r ← findDeclarationRanges? c then return r.selectionRange.pos.line
  return 0

/-- The line of a declaration written in the source; `none` for one that Lean generated
(`ctorIdx`, `noConfusionType`, `mk.injEq`, `mk.sizeOf_spec`). -/
def sourceLine? (n : Name) : MetaM (Option Nat) :=
  return (← findDeclarationRanges? n).map (·.selectionRange.pos.line)

/-- The kind of a library constant: `theorem`, `prop instance`, a definition kind (`prop structure`
for a structure in `Prop`), `syntax` for notations, or `none` for constructors, recursors and
projections. -/
def kindOf (ci : ConstantInfo) : MetaM (Option String) := do
  let env ← getEnv
  let n := ci.name
  match ci with
  | .thmInfo _ => return some (if isInstanceCore env n then "prop instance" else "theorem")
  | .inductInfo _ =>
    if isClass env n then return "class"
    if !isStructure env n then return "inductive"
    return some (if ci.type.getForallBody.isProp then "prop structure" else "structure")
  | .defnInfo _ | .opaqueInfo _ =>
    if env.isProjectionFn n then return none
    if isInstanceCore env n then
      return some (if (← isProp ci.type) then "prop instance" else "instance")
    if ci.type.getForallBody.getAppFn.constName?.any (·.getRoot == `Lean) then return "syntax"
    if ci matches .opaqueInfo _ then return "opaque"
    return some (if (← getReducibilityStatus n) matches .reducible then "abbrev" else "def")
  | _ => return none

/-- A term fixed by typing: a proof, or a type or type family (not a proposition). -/
def typed (a : Expr) : MetaM Bool := do
  if ← isProof a then return true
  forallTelescopeReducing (← inferType a) fun _ s => return s.isSort && !s.isProp

/-- Argument `i` of an application is fixed by typing: implicit, an instance, or `typed`. -/
def typedArg (info : FunInfo) (i : Nat) (a : Expr) : MetaM Bool := do
  if info.paramInfo[i]?.any (!·.binderInfo.isExplicit) then return true
  typed a

/-- A fixed argument: a literal, or a constant applied to literals and arguments fixed by typing
only (`1`, `Set.univ`, `ContinuousLinearMap.id 𝕜 E`), possibly under `fun`. -/
def fixedArg (a : Expr) : MetaM Bool := lambdaTelescope a fun _ b => do
  if b.isLit then return true
  let .const .. := b.getAppFn | return false
  let args := b.getAppArgs
  let info ← getFunInfoNArgs b.getAppFn args.size
  for h : i in [:args.size] do
    unless args[i].isLit || (← typedArg info i args[i]) do return false
  return true

/-- `a` without a coercion (`⇑f` is `f`). -/
def uncoe (a : Expr) : MetaM Expr := do
  let .const c _ := a.getAppFn | return a
  let some info ← getCoeFnInfo? c | return a
  return if a.getAppNumArgs == info.numArgs then a.getArg! info.coercee else a

/-- If the definition `n := v` is a wrapper, the constant it applies and, through `inferInstance`,
the instance: after eta-reduction `v = fun xs => c a₁ … aₘ`, where `c` is not a constructor, each
`aᵢ` not fixed by typing is one of `xs` (possibly coerced), in order, or a fixed argument, and every
explicit `x` not fixed by typing occurs in the value or in the type `t`. -/
def wrapped? (n : Name) (t v : Expr) : MetaM (Option (Name × Name)) := do
  let env ← getEnv
  lambdaTelescope v.eta fun xs body => do
    let type ← instantiateForall t xs
    let .const c _ := body.getAppFn | return none
    if c == n || auxiliary env c || (env.find? c).any (· matches .recInfo _ | .ctorInfo _) then
      return none
    for x in xs do
      unless (← x.fvarId!.getDecl).binderInfo.isExplicit do continue
      if !(← typed x) && !body.containsFVar x.fvarId! && !type.containsFVar x.fvarId! then
        return none
    let args := body.getAppArgs
    let info ← getFunInfoNArgs body.getAppFn args.size
    let mut next := 0
    for h : i in [:args.size] do
      let a := args[i]
      if ← typedArg info i a then continue
      let x ← uncoe a
      match xs.findIdx? (· == x) with
      | some k => if k < next then return none else next := k + 1
      | none => unless ← fixedArg a do return none
    let target := if c == ``inferInstance || c == .mkSimple "inferInstanceAs" then
      (args.back?.bind (·.getAppFn.constName?)).getD c else c
    return some (c, target)

/-- The head of a statement and of its left-hand side (`=`, `≠`, `↔`, `HEq`); `¬ p` reads as `p`,
`⇑f x` as `f`. -/
def statementHeads (t : Expr) : List Name :=
  let p := t.getForallBody
  let p := if p.isAppOfArity ``Not 1 then p.appArg! else p
  let head := fun (e : Expr) =>
    (if e.isAppOf ``DFunLike.coe && e.getAppNumArgs ≥ 5 then e.getArg! 4 else e).getAppFn.constName?
  let lhs := if p.isAppOfArity ``Eq 3 || p.isAppOfArity ``Ne 3 then some (p.getArg! 1)
    else if p.isAppOfArity ``Iff 2 then some (p.getArg! 0)
    else if p.isAppOfArity ``HEq 4 then some (p.getArg! 1) else none
  (head p).toList ++ (lhs.bind head).toList

def place (n m : Name) (line : Nat) : Json :=
  Json.mkObj [("name", toJson n.toString), ("module", toJson m.toString), ("line", toJson line)]

def emit (tag : String) (j : Json) : IO Unit := IO.println s!"{tag} {j.compress}"

#eval show MetaM Unit from do
  let env ← getEnv
  let simps ← getSimpTheorems
  let extHeads : NameSet := (Ext.extExtension.getState env).tree.values.foldl (init := {})
    fun s (t : Ext.ExtTheorem) => match t.keys[0]? with
      | some (DiscrTree.Key.const c _) => s.insert c | _ => s
  -- The library theorems and Prop instances with their canonical statements, and its definitions.
  let mut thms : Array (Name × Name × Nat × Expr) := #[]
  let mut defs : Array (Name × Name × Nat × String) := #[]
  let mut counts : Std.HashMap (Name × String) Nat := {}
  for h : i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless m.getRoot == libraryRoot do continue
    let imports := env.header.moduleData[i]!.imports.filterMap fun j =>
      if j.module.getRoot == libraryRoot then some (toJson j.module.toString) else none
    emit "HEADER" (Json.mkObj [("module", toJson m.toString), ("imports", Json.arr imports)])
    for ci in env.header.moduleData[i]!.constants do
      let n := ci.name
      if auxiliary env n then continue
      let some line ← sourceLine? n | continue
      let some kind ← withCurrHeartbeats (kindOf ci) | continue
      counts := counts.insert (m, kind) (counts.getD (m, kind) 0 + 1)
      if Linter.isDeprecated env n then
        emit "DEPRECATED" (place n m line)
      if isPrivateName n && kind != "syntax" then
        emit "PRIVATE" ((place n m line).setObjVal! "kind" (toJson kind))
      if kind == "theorem" || kind == "prop instance" then
        thms := thms.push (n, m, line, canonical ci.type)
      else if kind != "syntax" then
        defs := defs.push (n, m, line, kind)
        if let .defnInfo d := ci then
          if let some (c, target) ← withCurrHeartbeats (wrapped? n d.type d.value) then
            emit "WRAPPER" (((place n m line).setObjVal! "kind" (toJson kind)).setObjVal!
              "wrapped" (toJson c.toString) |>.setObjVal! "target" (toJson target.toString))
  for ((m, kind), k) in counts.toArray do
    emit "COUNT" (Json.mkObj [("module", toJson m.toString), ("kind", toJson kind),
      ("count", toJson k)])
  -- Per definition: theorems mentioning it, `@[simp]` theorems headed by it, an `@[ext]` theorem.
  let defNames : NameSet := defs.foldl (fun s d => s.insert d.1) {}
  let mut mentions : Std.HashMap Name Nat := {}
  let mut simpHeads : Std.HashMap Name Nat := {}
  for (n, _, _, t) in thms do
    for c in t.getUsedConstants do
      if defNames.contains c then mentions := mentions.insert c (mentions.getD c 0 + 1)
    if simps.isLemma (.decl n) then
      for c in (statementHeads t).eraseDups do
        if defNames.contains c then simpHeads := simpHeads.insert c (simpHeads.getD c 0 + 1)
  for (n, m, line, kind) in defs do
    let mut j := ((place n m line).setObjVal! "kind" (toJson kind)).setObjVal! "mentions"
      (toJson (mentions.getD n 0)) |>.setObjVal! "simp" (toJson (simpHeads.getD n 0))
    if kind == "structure" then j := j.setObjVal! "ext" (toJson (extHeads.contains n))
    emit "DEF" j
  -- Duplicate statements: library pairs, then library theorems that a host constant states.
  let mut byHash : Std.HashMap UInt64 (Array Nat) := {}
  let mut skeletons : Std.HashSet (UInt32 × Nat × Name) := {}
  for h : k in [:thms.size] do
    let t := thms[k].2.2.2
    byHash := byHash.insert t.hash ((byHash.getD t.hash #[]).push k)
    skeletons := skeletons.insert (skeleton t)
  for (_, ks) in byHash.toArray do
    for h : a in [:ks.size] do
      for h' : b in [a + 1:ks.size] do
        let (n₁, m₁, l₁, t₁) := thms[ks[a]]!
        let (n₂, m₂, l₂, t₂) := thms[ks[b]]!
        if t₁ == t₂ then
          emit "DUPLICATE" (Json.mkObj [("first", place n₁ m₁ l₁), ("second", place n₂ m₂ l₂)])
  let mut hostConstants := 0
  for h : i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless hostRoots.contains m.getRoot do continue
    for ci in env.header.moduleData[i]!.constants do
      let n := ci.name
      if isPrivateName n || auxiliary env n then continue
      hostConstants := hostConstants + 1
      unless skeletons.contains (skeleton ci.type) do continue
      let t := canonical ci.type
      for k in byHash.getD t.hash #[] do
        let (n₁, m₁, l₁, t₁) := thms[k]!
        if t₁ == t then
          emit "HOST" (Json.mkObj [("theorem", place n₁ m₁ l₁),
            ("host", place n m (← lineOf n))])
  emit "DONE" (Json.mkObj [("statements", toJson thms.size), ("definitions", toJson defs.size),
    ("host_constants", toJson hostConstants)])
"""


def host_roots() -> str:
    return "[" + ", ".join(f"`{r}" for r in HOST_ROOTS) + "]"


def run_lean(module: str, src: str, tmp: pathlib.Path) -> list[str]:
    path = tmp / f"Dump{module}.lean"
    path.write_text(src, encoding="utf-8")
    run = subprocess.run(["lake", "env", "lean", str(path)], cwd=HERE, capture_output=True,
                         text=True)
    if run.returncode != 0:
        sys.exit(f"FAIL: loading {module}:\n{run.stdout[-2000:]}{run.stderr[-2000:]}")
    return run.stdout.splitlines()


def forbidden(module: str) -> bool:
    return module in FORBIDDEN


def open_target(module: str) -> bool:
    """An `OpenTargets*` module: its first name component, unquoted, starts with `OpenTargets`."""
    first = re.match(r"«([^»]*)»|[^.]+", module)
    return bool(first) and (first.group(1) or first.group()).startswith(OPEN_TARGETS)


def env_violations(module: str, lines: list[str]) -> list[str]:
    """The umbrella-import and open-target violations in the module list that a `DUMP` or `MODULES`
    run printed."""
    imported = [line.split()[1] for line in lines if line.startswith("IMPORTED ")]
    return ([f"the environment of {module} contains {m}" for m in imported if forbidden(m)]
            + [f"the environment of {module} contains the open target {m}" for m in imported
               if open_target(m)])


def sorry_env_violations(module: str, lines: list[str], repo: set[str],
                         allowed=lambda where: False) -> list[str]:
    """The constants with `sorry` in their type or value that `DECLARED_AXIOMS` (or the open-target
    check) printed in a repo module of the environment of `module`, outside the `allowed` modules
    (`Challenge`, the open targets)."""
    out = []
    for line in lines:
        if line.startswith("SORRY "):
            _, where, name = line.split(maxsplit=2)
            if where in repo and not allowed(where):
                out.append(f"{where} uses `sorry` in {name} (in the environment of {module}); "
                           f"`--wfail` misses a `sorry` whose warning is off")
    return out


def axiom_env_violations(module: str, lines: list[str], repo: set[str]) -> list[str]:
    """The axioms that `DECLARED_AXIOMS` printed in a repo module of the environment of `module`."""
    out = []
    for line in lines:
        if line.startswith("AXIOM "):
            _, where, name = line.split(maxsplit=2)
            if where in repo:
                out.append(f"{where} declares the axiom {name} (in the environment of {module})")
    return out


def source_index() -> tuple[dict[str, pathlib.Path], list[str]]:
    """Every `.lean` source of the repo and of `.lake/packages` by module name (the repo first),
    and the repo's modules."""
    index: dict[str, pathlib.Path] = {}
    repo: list[str] = []
    for base in [HERE, *sorted((HERE / ".lake" / "packages").glob("*"))]:
        for root, dirs, files in os.walk(base):
            dirs[:] = [d for d in dirs if not d.startswith(".") and d != "lake-packages"]
            for f in files:
                if f.endswith(".lean"):
                    relative = pathlib.Path(root, f).relative_to(base)
                    name = module_name(relative.with_suffix("").parts)
                    index.setdefault(name, pathlib.Path(root, f))
                    if base == HERE:
                        repo.append(name)
    return index, repo


def source_violations(
        sources: tuple[dict[str, pathlib.Path], list[str]] | None = None
) -> tuple[int, list[str], list[str]]:
    """The number of repo `.lean` files; each one other than the joint-import test whose import
    closure (read from the sources of the repo and of `.lake/packages`) reaches the umbrella
    `Mathlib`, and each one outside the open
    targets whose closure reaches an open target, with the chain; and each imported module outside
    the toolchain that no source defines, whose closure is therefore unchecked."""
    index, repo = sources or source_index()
    headers: dict[str, list[str]] = {}
    unindexed: dict[str, str] = {}

    def imports(module: str) -> list[str]:
        if module not in headers:
            headers[module] = (header_imports(index[module].read_text(encoding="utf-8"))
                               if module in index else [])
            for i in headers[module]:
                if i not in index and i.split(".")[0] not in TOOLCHAIN_ROOTS and not forbidden(i):
                    unindexed.setdefault(i, module)
        return headers[module]

    def chain(module: str, bad, memo: dict[str, list[str] | None]) -> list[str] | None:
        if module not in memo:
            memo[module] = None  # an import cycle is Lean's error, not this check's
            if bad(module):
                memo[module] = [module]
                return memo[module]
            deps = imports(module)
            memo[module] = next(([module, *c] for i in deps if (c := chain(i, bad, memo))), None)
        return memo[module]

    sys.setrecursionlimit(20000)
    umbrella: dict[str, list[str] | None] = {}
    targets: dict[str, list[str] | None] = {}
    violations = [f"{m} imports {' -> '.join(c[1:])}" for m in sorted(repo) if m != JOINT_IMPORT
                  if (c := chain(m, forbidden, umbrella))]
    violations += [f"{m} imports {' -> '.join(c[1:])}: {OPEN_TARGETS} is imported by nothing"
                   for m in sorted(repo) if not open_target(m)
                   if (c := chain(m, open_target, targets))]
    return len(repo), violations, [f"{i} (imported by {m})" for i, m in sorted(unindexed.items())]


def repo_sources() -> list[pathlib.Path]:
    """Every `.lean` file of the repo (outside `.lake` and other dot directories)."""
    out = []
    for root, dirs, files in os.walk(HERE):
        dirs[:] = sorted(d for d in dirs if not d.startswith(".") and d != "lake-packages")
        out += [pathlib.Path(root, f) for f in sorted(files) if f.endswith(".lean")]
    return out


def axiom_sources() -> tuple[int, list[str]]:
    """The number of repo `.lean` files, and each line of one where a banned token (`BANNED`)
    occurs as code."""
    sources = repo_sources()
    return len(sources), [f"{path.relative_to(HERE)}:{found}" for path in sources
                          for found in banned_tokens(path.read_text(encoding="utf-8"))]


def report(failures: list[str]) -> int:
    for failure in dict.fromkeys(failures):
        print(f"FAIL: {failure}", file=sys.stderr)
    return 1 if failures else 0


def unchecked_failures(unindexed: list[str]) -> list[str]:
    """Fail closed: a missing source could conceal a transitive import of the umbrella."""
    return [f"{m} has no source in the repo or .lake/packages; cannot check its import closure"
            for m in unindexed]


def axioms_main() -> int:
    """No banned token (`axiom`, `set_option`, `native_decide`, `interpolatedStr`) in the code of
    any repo source; needs no toolchain."""
    count, failures = axiom_sources()
    if report(failures):
        return 1
    words = [f"`{w}`" for w in BANNED]
    print(f"No {', '.join(words[:-1])} or {words[-1]} in the code of the {count} repo source files")
    return 0


def test_axioms_main() -> int:
    """Read the output of the Lake test target for every test source."""
    build = HERE / ".lake" / "build" / "lib" / "lean"
    modules = []
    failures = []
    for source in sorted((HERE / "tests").rglob("*.lean")):
        relative = source.relative_to(HERE)
        olean = (build / relative).with_suffix(".olean")
        if not olean.is_file():
            failures.append(f"{relative}: missing {olean.relative_to(HERE)}, run `lake build tests`")
        else:
            modules.append((module_name(relative.with_suffix("").parts), olean))
    if failures or not modules:
        return report(failures or ["no Lean test modules found"])
    files = "[" + ", ".join(f"({json.dumps(m)}, {json.dumps(str(o))})" for m, o in modules) + "]"
    with tempfile.TemporaryDirectory() as tmp:
        lines = run_lean("Tests", TEST_AXIOMS.replace("FILES", files), pathlib.Path(tmp))
    read = {line.split()[1] for line in lines if line.startswith("READ ")}
    failures += [f"{m}: its .olean was not read" for m, _ in modules if m not in read]
    failures += [f"{line.split()[1]} declares the axiom {line.split(maxsplit=2)[2]}"
                 for line in lines if line.startswith("AXIOM ")]
    failures += sorry_env_violations("the tests", lines, {m for m, _ in modules})
    if report(failures):
        return 1
    print(f"No axiom declared and no `sorry` used in the {len(modules)} compiled test modules")
    return 0


def joint_import_failures(index: dict[str, pathlib.Path]) -> list[str]:
    """The joint-import test is present and imports exactly `JOINT_IMPORTS`, in that order."""
    if JOINT_IMPORT not in index:
        return [f"{JOINT_IMPORT} is missing; it imports {' and '.join(JOINT_IMPORTS)} together"]
    found = header_imports(index[JOINT_IMPORT].read_text(encoding="utf-8"))
    if found != JOINT_IMPORTS:
        return [f"{JOINT_IMPORT} imports {found}; it must import exactly {JOINT_IMPORTS}"]
    return []


def imports_main() -> int:
    """The joint-import, umbrella-import and open-target guard and the axiom declarations of the
    repo modules of `PseudoRiemannian`; run after `lake build PseudoRiemannian tests`."""
    sources = source_index()
    count, failures, unindexed = source_violations(sources)
    failures += unchecked_failures(unindexed)
    failures += joint_import_failures(sources[0])
    with tempfile.TemporaryDirectory() as tmp:
        checks = MODULES + DECLARED_AXIOMS + TRANSITIVE_AXIOMS + PENROSE_STATEMENTS
        lines = run_lean("PseudoRiemannian", checks.replace("MODULE", "PseudoRiemannian")
                         .replace("HOST_ROOTS", host_roots()), pathlib.Path(tmp))
    included = {line.removeprefix("IMPORTED ") for line in lines if line.startswith("IMPORTED ")}
    for module in sorted(sources[1]):
        if module.startswith("PseudoRiemannian.") and module not in included:
            failures.append(f"{module} is absent from the library import closure")
    failures += env_violations("PseudoRiemannian", lines)
    failures += axiom_env_violations("PseudoRiemannian", lines, set(sources[1]))
    failures += sorry_env_violations("PseudoRiemannian", lines, set(sources[1]))
    if report(failures):
        return 1
    print(next(line for line in lines if line.startswith("Checked transitive axioms")))
    print(f"Joint import: {JOINT_IMPORT} imports {' and '.join(JOINT_IMPORTS)}; no other of "
          f"the {count} repo source files imports the umbrella Mathlib, which is not among the "
          f"{sum(line.startswith('IMPORTED ') for line in lines)} modules of PseudoRiemannian; "
          f"no source outside {OPEN_TARGETS} and no module of PseudoRiemannian is an open target "
          f"or imports one; no repo module of PseudoRiemannian declares an axiom or uses "
          f"`sorry`")
    return 0


def build_warnings(log: str) -> list[str]:
    """The warnings of a `lake build OpenTargets` log other than "declaration uses `sorry`" in an
    `OpenTargets` file: a library module that only `OpenTargets` imports is built here first."""
    return [line for line in log.splitlines()
            if line.startswith("warning:") and not SORRY_WARNING.fullmatch(line)]


def open_target_failures(lines: list[str], manifest: str | None) -> tuple[int, list[str]]:
    """The number of targets and the failures in an `OPEN_TARGETS_CHECK` run's output: the umbrella
    `Mathlib` in its environment, every `BAD` line, a target whose docstring is missing or does not
    begin with its status (`OPEN_STATUS`), a missing final `CHECKED` line, and a target count that
    `formalization.yaml` (`manifest`, `None` if absent) does not state."""
    failures = env_violations(OPEN_TARGETS, [line for line in lines if not (
        line.startswith("IMPORTED ") and open_target(line.split()[1]))])
    failures += [line[len("BAD "):] for line in lines if line.startswith("BAD ")]
    for line in lines:
        if line.startswith("TARGET "):
            name, doc = json.loads(line[len("TARGET "):])
            if doc is None:
                failures.append(f"{name}: no docstring; a target's begins with its status, `Open`")
            elif not OPEN_STATUS.match(doc):
                failures.append(f"{name}: its docstring does not begin with its status, "
                                f"`Open` then `.` or `:` (`**Open.**`)")
    checked = [line for line in lines if line.startswith("CHECKED ")]
    if not checked:
        failures.append("the check of OpenTargets did not run to its end")
        return 0, failures
    count = int(checked[-1].split()[1])
    stated = TARGET_COUNT.search(manifest) if manifest is not None else None
    if manifest is None:
        failures.append(f"formalization.yaml is missing; it must state "
                        f"\"number of open targets: {count}\"")
    elif not stated or int(stated.group(1)) != count:
        failures.append(f"formalization.yaml must state \"number of open targets: {count}\"")
    return count, failures


def library_closure(index: dict[str, pathlib.Path]) -> set[str]:
    """The import closure of `PseudoRiemannian.lean`, read from the sources (`source_index`)."""
    seen: set[str] = set()
    todo = ["PseudoRiemannian"]
    while todo:
        module = todo.pop()
        if module not in seen and module in index:
            seen.add(module)
            todo += header_imports(index[module].read_text(encoding="utf-8"))
    return seen


def outside_library(lines: list[str], repo: set[str], closure: set[str]) -> list[str]:
    """The repo modules outside the open targets in the environment that an `OPEN_TARGETS_CHECK` run
    printed, which `PseudoRiemannian.lean` does not import: `lake build --wfail PseudoRiemannian`
    does not build them, so a `sorry` in one would reach a statement unchecked."""
    imported = [line.split()[1] for line in lines if line.startswith("IMPORTED ")]
    return [f"the environment of {OPEN_TARGETS} contains {m}, a repo module that "
            f"PseudoRiemannian.lean does not import; a target is stated on the library"
            for m in imported if m in repo and not open_target(m) and m not in closure]


def open_target_token_failures(paths: list[pathlib.Path]) -> list[str]:
    """Each token of `OPEN_TARGET_BANNED` in the code of an open-target source: `example` would
    state a target without a name, which no check sees; a meta command (`run_cmd`, `#eval`) could
    declare a theorem with no source position, and an option setter change an option such as
    `autoImplicit` with no `set_option` token."""
    out = []
    for path in paths:
        code = code_only(path.read_text(encoding="utf-8"))
        for word, pattern in OPEN_TARGET_BANNED.items():
            for m in pattern.finditer(code):
                line = code.count("\n", 0, m.start()) + 1
                out.append(f"{path.relative_to(HERE)}:{line}: " + (
                    "an `example`; a target is a named theorem" if word == "example" else
                    f"`{word}`; OpenTargets states theorems, with no meta command or option"))
    return out


def open_targets_main() -> int:
    """`lake build OpenTargets` with only `sorry` warnings, then the exact-statement check."""
    build = subprocess.run(["lake", "build", OPEN_TARGETS], cwd=HERE, capture_output=True,
                           text=True)
    log = build.stdout + build.stderr
    print(log, end="" if log.endswith("\n") else "\n", flush=True)
    if build.returncode != 0:
        return report([f"lake build {OPEN_TARGETS} failed"])
    failures = [f"lake build {OPEN_TARGETS}: {w}" for w in build_warnings(log)]
    index, repo = source_index()
    modules = sorted(m for m in repo if open_target(m))
    failures += open_target_token_failures([index[m] for m in modules])
    with tempfile.TemporaryDirectory() as tmp:
        lines = run_lean(OPEN_TARGETS, OPEN_TARGETS_CHECK
                         .replace("IMPORTS", "\n".join(f"import {m}" for m in modules))
                         .replace("HOST_ROOTS", host_roots()), pathlib.Path(tmp))
    failures += outside_library(lines, set(repo), library_closure(index))
    failures += sorry_env_violations(OPEN_TARGETS, lines, set(repo), open_target)
    manifest = HERE / "formalization.yaml"
    count, more = open_target_failures(
        lines, manifest.read_text(encoding="utf-8") if manifest.exists() else None)
    if report(failures + more):
        return 1
    print(f"{OPEN_TARGETS}: {len(modules)} modules, {count} targets; theorems only, no `sorry` a "
          f"statement depends on, every library module it reaches in the root's closure and "
          f"`sorry`-free, axioms within {', '.join(sorted(AXIOMS | {'sorryAx'}))}")
    return 0


BASELINE = pathlib.Path("scripts") / "census-baseline.json"
EXCEPTIONS = pathlib.Path("scripts") / "census-exceptions.json"
CENSUS_REPORT = pathlib.Path(".lake") / "census.json"
# Only duplicate statements have unordered keys. All other pairs are directional.
CENSUS_SETS = {"duplicates": "duplicate statement", "host_duplicates": "statement Mathlib has",
               "wrappers": "wrapper", "layering": "layering violation"}
CENSUS_NAMES = {"deprecated": "deprecated declaration", "private": "private declaration"}
CENSUS_TAGS = {"DUPLICATE": "duplicates", "HOST": "host_duplicates", "WRAPPER": "wrappers",
               "DEPRECATED": "deprecated", "PRIVATE": "private", "DEF": "api",
               "HEADER": "headers"}
# (g) The directories of `ToMathlib` below geometry: none of their files imports `GEOMETRY`.
LOWER_LAYERS = {"Analysis", "LinearAlgebra", "Topology", "Algebra", "RingTheory", "MeasureTheory",
                "Order", "Data", "Logic"}
GEOMETRY = "PseudoRiemannian.ToMathlib.Geometry"
# The kinds that `CENSUS` counts as definitions (the keywords, and data-carrying instances); a Prop
# instance and a notation are not.
DEFINITION_KINDS = {"def", "abbrev", "opaque", "structure", "prop structure", "class", "inductive",
                    "instance"}


def directory_counts(counts: list[dict], depth: int | None = None) -> dict[str, dict[str, int]]:
    """Per directory of the library (or per subtree at `depth`, 2 for `PseudoRiemannian/ToMathlib`):
    the number of definitions, of theorems and of each kind, from the `COUNT` lines."""
    out: dict[str, dict[str, int]] = {}
    for c in counts:
        directory = "/".join(c["module"].split(".")[:-1][:depth]) or "."
        row = out.setdefault(directory, {"definitions": 0, "theorems": 0})
        row[c["kind"]] = row.get(c["kind"], 0) + c["count"]
        row["definitions"] += c["count"] if c["kind"] in DEFINITION_KINDS else 0
        row["theorems"] += c["count"] if c["kind"] == "theorem" else 0
    return dict(sorted(out.items()))


def layering(headers: list[dict]) -> list[dict]:
    """Each import of a module under `GEOMETRY` by a file of `LOWER_LAYERS`, from the `HEADER`
    lines (a library module and the library modules it imports)."""
    out = []
    for header in headers:
        parts = header["module"].split(".")
        if parts[:2] == ["PseudoRiemannian", "ToMathlib"] and set(parts[2:3]) & LOWER_LAYERS:
            out += [{"file": "/".join(parts) + ".lean", "imports": m} for m in header["imports"]
                    if m == GEOMETRY or m.startswith(GEOMETRY + ".")]
    return out


def parse_census(lines: list[str]) -> dict:
    """The report of a `CENSUS` run from its output; `ValueError` if it did not run to its end."""
    report: dict = {kind: [] for kind in CENSUS_TAGS.values()}
    counts, done = [], None
    for line in lines:
        tag, _, payload = line.partition(" ")
        if tag in CENSUS_TAGS:
            report[CENSUS_TAGS[tag]].append(json.loads(payload))
        elif tag == "COUNT":
            counts.append(json.loads(payload))
        elif tag == "DONE":
            done = json.loads(payload)
    if done is None:
        raise ValueError("the census did not run to its end")
    if len(report["api"]) != done["definitions"]:
        raise ValueError(f"{len(report['api'])} definitions printed of {done['definitions']}")
    report["layering"] = layering(report.pop("headers"))
    return report | done | {"top_directories": directory_counts(counts, 2),
                            "directories": directory_counts(counts)}


def census_sets(report: dict) -> dict:
    """Return all ratcheted pairs and names in sorted order, with their counts."""
    sets = {
        "duplicates": sorted(sorted([d["first"]["name"], d["second"]["name"]])
                             for d in report["duplicates"]),
        "host_duplicates": sorted([d["theorem"]["name"], d["host"]["name"]]
                                  for d in report["host_duplicates"]),
        "wrappers": sorted([w["name"], w["target"]] for w in report["wrappers"]),
        "layering": sorted([g["file"], g["imports"]] for g in report["layering"])}
    counts = {kind: len(entries) for kind, entries in sets.items()}
    names = {kind: sorted(d["name"] for d in report[kind]) for kind in CENSUS_NAMES}
    return {"counts": counts | {kind: len(report[kind]) for kind in CENSUS_NAMES}, **sets,
            "names": names}


def census_key(kind: str, entry: list[str]) -> tuple[str, ...]:
    """Preserve both ends of a directed pair, including the target of a wrapper."""
    return tuple(sorted(entry)) if kind == "duplicates" else tuple(entry)


def read_exceptions(path: pathlib.Path) -> tuple[list[dict], list[str]]:
    """Read reviewed exceptions, rejecting malformed entries and repeated canonical keys."""
    if not path.exists():
        return [], []
    try:
        items = json.loads(path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as e:
        return [], [f"{path.name} is not JSON: {e}"]
    if not isinstance(items, list):
        return [], [f"{path.name} must hold a list of exceptions"]
    good, bad, seen = [], [], set()
    for e in items:
        kind = e.get("set") if isinstance(e, dict) else None
        entry = e.get("entry") if isinstance(e, dict) else None
        if not (isinstance(kind, str) and kind in CENSUS_SETS | CENSUS_NAMES
                and isinstance(entry, list) and len(entry) == (1 if kind in CENSUS_NAMES else 2)
                and all(isinstance(x, str) and x.strip() for x in entry)
                and isinstance(e.get("reason"), str) and e["reason"].strip()):
            bad.append(f"malformed exception {json.dumps(e, ensure_ascii=False)}: it needs a set, "
                       "a single name or a pair as appropriate, and a non-empty reason")
            continue
        key = (kind, census_key(kind, entry))
        if key in seen:
            bad.append(f"duplicate exception key for {kind}: {' '.join(entry)}")
            continue
        seen.add(key)
        good.append(e)
    return good, bad


def apply_exceptions(current: dict, exceptions: list[dict]) -> tuple[dict, list[str], list[str]]:
    """The debt of `current` (its sets and counts without the excepted entries), each exception
    used (with its reason) and each exception that matches no current entry."""
    debt = {"counts": dict(current["counts"])}
    names = {}
    used, matched = [], set()
    reasons = {(e["set"], census_key(e["set"], e["entry"])): e["reason"] for e in exceptions}
    for kind in [*CENSUS_SETS, *CENSUS_NAMES]:
        entries = current[kind] if kind in CENSUS_SETS else [[n] for n in current["names"][kind]]
        kept = []
        for entry in entries:
            key = (kind, census_key(kind, entry))
            if key in reasons:
                matched.add(key)
                used.append(f"{kind}: {' '.join(entry)}: {reasons[key]}")
            else:
                kept.append(entry)
        debt["counts"][kind] = len(kept)
        if kind in CENSUS_SETS:
            debt[kind] = kept
        else:
            names[kind] = [entry[0] for entry in kept]
    stale = [f"{kind}: {' '.join(key)}" for kind, key in reasons if (kind, key) not in matched]
    return debt | {"names": names}, used, stale


def ratchet(baseline: dict, current: dict) -> tuple[list[str], list[str]]:
    """Report each new and resolved key. A legacy count authorizes no unnamed declarations."""
    failures, notices = [], []
    for kind, label in CENSUS_SETS.items():
        old = {census_key(kind, e) for e in baseline.get(kind, [])}
        new = {census_key(kind, e) for e in current[kind]}
        join = {"layering": " imports ", "wrappers": " → "}.get(kind, " = ")
        failures += [f"new {label}: {join.join(k)}" for k in sorted(new - old)]
        notices += [f"resolved {label}: {join.join(k)}" for k in sorted(old - new)]
    for kind, label in CENSUS_NAMES.items():
        old = set(baseline.get("names", {}).get(kind, []))
        new = set(current["names"][kind])
        failures += [f"new {label}: {name}" for name in sorted(new - old)]
        notices += [f"resolved {label}: {name}" for name in sorted(old - new)]
    return failures, notices


def read_baseline(path: pathlib.Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def update_baseline(path: pathlib.Path, current: dict) -> list[str]:
    """Write `current` to the baseline at `path` only if no new key is introduced."""
    if path.exists() and (failures := ratchet(read_baseline(path), current)[0]):
        return failures + ["the baseline only shrinks; remove the new entries instead"]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(current, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return []


def census_main(update: bool = False) -> int:
    """Run `CENSUS` on the compiled library with Mathlib, write the report, and ratchet it against
    the baseline (or, with `update`, rewrite the baseline when nothing is new)."""
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        lines = run_lean("Census", CENSUS
                         .replace("IMPORTS", "\n".join(f"import {m}" for m in JOINT_IMPORTS))
                         .replace("HOST_ROOTS", host_roots()), pathlib.Path(tmp))
    try:
        found = parse_census(lines)
    except ValueError as e:
        return report([str(e)])
    found["seconds"] = round(time.monotonic() - start, 1)
    (HERE / CENSUS_REPORT).parent.mkdir(exist_ok=True)
    (HERE / CENSUS_REPORT).write_text(json.dumps(found, ensure_ascii=False, indent=1) + "\n",
                                      encoding="utf-8")
    current = census_sets(found)
    counts = current["counts"]
    print(f"Census of {found['statements']} library statements and {found['definitions']} "
          f"definitions against {found['host_constants']} Mathlib constants in "
          f"{found['seconds']} s: (a) {counts['duplicates']} duplicate pairs and "
          f"{counts['host_duplicates']} statements Mathlib has, (b) {counts['wrappers']} "
          f"wrappers, (c) {counts['deprecated']} deprecated, (d) {counts['private']} private, "
          f"(g) {counts['layering']} layering violations; report in {CENSUS_REPORT}")
    exceptions, malformed = read_exceptions(HERE / EXCEPTIONS)
    debt, used, stale = apply_exceptions(current, exceptions)
    for exception in used:
        print(f"EXCEPTION: {exception}")
    for exception in stale:
        print(f"NOTICE: unused exception {exception}; remove it from {EXCEPTIONS}")
    if update:
        if report(malformed or update_baseline(HERE / BASELINE, debt)):
            return 1
        print(f"Wrote {BASELINE}")
        return 0
    if not (HERE / BASELINE).exists():
        return report([f"{BASELINE} is missing; run --census --update-baseline"])
    failures, notices = ratchet(read_baseline(HERE / BASELINE), debt)
    for notice in notices:
        print(f"NOTICE: {notice}")
    if notices:
        print("NOTICE: run `check-types.py --census --update-baseline` to lock the gain in")
    return report(malformed + failures)


MODES = {"--axioms": axioms_main, "--imports": imports_main, "--test-axioms": test_axioms_main,
         "--census": census_main}
if (HERE / "OpenTargets.lean").is_file():
    MODES["--open-targets"] = open_targets_main

if __name__ == "__main__":
    update = sys.argv[1:] == ["--census", "--update-baseline"]
    if not update and (len(sys.argv) > 2 or (sys.argv[1:] and sys.argv[1] not in MODES)):
        sys.exit(f"usage: check-types.py [{' | '.join(MODES)} | --census --update-baseline]")
    if update:
        sys.exit(census_main(update=True))
    if sys.argv[1:]:
        sys.exit(MODES[sys.argv[1]]())
    sys.exit(axioms_main() or imports_main() or test_axioms_main())
