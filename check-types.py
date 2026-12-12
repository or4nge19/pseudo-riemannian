#!/usr/bin/env python3
"""Audit the standalone pseudo-Riemannian library and its regression modules.

Without flags, run the source, import, theorem and compiled-test checks after
`lake build --wfail PseudoRiemannian tests`. The three checks can also run individually.

The source scan follows imports, including files outside the library root. The compiled
environment must cover every library module. The library must import together with Mathlib: the
joint-import test `tests/JointImport.lean` imports both, so a declaration that redeclares a
Mathlib name fails `lake build tests`, and no other source imports the umbrella `Mathlib`. Lean
checks the transitive axiom dependencies
of the library theorems. Test files are read separately because they can introduce local fixtures
under the same declaration name. The source scanner ignores comments and literals and scans
Lean expressions embedded in interpolated strings.
"""

from __future__ import annotations

import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile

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

# Lean stores transitive dependencies even for imported opaque proofs.
PROOF_AXIOMS = r"""
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for h : i in [:env.header.moduleNames.size] do
    if env.header.moduleNames[i].getRoot == `PseudoRiemannian then
      for ci in env.header.moduleData[i]!.constants do
        if ci matches .thmInfo _ then
          let deps ← collectAxioms ci.name
          for dep in deps do
            unless allowed.contains dep do
              throwError "{ci.name} depends on {dep}"
          count := count + 1
  if count == 0 then throwError "expected library theorems"
  IO.println s!"Checked transitive axioms of {count} library theorems"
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
        lines = run_lean("PseudoRiemannian", (MODULES + DECLARED_AXIOMS + PROOF_AXIOMS)
                         .replace("MODULE", "PseudoRiemannian")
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


MODES = {"--axioms": axioms_main, "--imports": imports_main, "--test-axioms": test_axioms_main}
if (HERE / "OpenTargets.lean").is_file():
    MODES["--open-targets"] = open_targets_main

if __name__ == "__main__":
    if len(sys.argv) > 2 or (sys.argv[1:] and sys.argv[1] not in MODES):
        sys.exit(f"usage: check-types.py [{' | '.join(MODES)}]")
    if sys.argv[1:]:
        sys.exit(MODES[sys.argv[1]]())
    sys.exit(axioms_main() or imports_main() or test_axioms_main())
