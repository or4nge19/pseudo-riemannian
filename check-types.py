#!/usr/bin/env python3
"""Check that `Challenge.lean` and `Solution.lean` elaborate the same statements.

`check-statements.py` compares text; this compares what Lean elaborated. After
`lake build Challenge Solution` it loads each module and prints, for every theorem of
`comparator.json`, its type as a full `Expr` (binder names dropped, so up to α-equivalence; no
pretty-printer elision), and the closure of non-Mathlib constants reachable from those types through
definition values. The two dumps must be identical, so a hypothesis smuggled into a statement, a
library constant reaching a statement, or a changed `Spec` definition all fail. The closure may not
contain axioms, opaque, partial or unsafe constants. In `Solution` every theorem may use only
`propext`, `Quot.sound` and `Classical.choice`. The scope is `comparator.json`, checked in both
directions against the theorems `Challenge` declares.

Mode K (`CLAUDE.md`, Ports): the staged pseudo-Riemannian fork reuses the declaration names of pin
`Mathlib.Geometry.Manifold.VectorBundle.Riemannian`, `Mathlib.Geometry.Manifold.Riemannian.*`,
`Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric` and
`Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita`, so no repo module may
import them, directly or transitively, and none may write `import Mathlib`.
`check-types.py --imports` checks this before any Palomar file exists: the import closure of every
repo `.lean` file through
the sources of the repo and `.lake/packages` (printing the offending chain; this covers modules the
root does not import yet), and the module list `env.header.moduleNames` of the built
`PseudoRiemannian`. Headers are read as Lean reads them: nested block comments are skipped, and a
doc comment ends the header. Quoted identifier components are normalized. An imported module
outside the toolchain with no source fails the check, since its closure cannot be followed.
The Palomar run repeats the source check and checks the environments of `Challenge` and
`Solution`.

Open targets (`docs/Standards.md` §2, 2026-11-28): an `OpenTargets*` module is one whose first name
component starts with `OpenTargets`. The same two halves reject any repo source outside them whose
import closure reaches one (through any header form), and any `OpenTargets*` module in the
environment of `PseudoRiemannian`, `Challenge` or `Solution`. `check-types.py --open-targets` runs
`lake build OpenTargets`, which fails on any warning other than "declaration uses `sorry`" in an
`OpenTargets*` file, then loads every `OpenTargets*` module on disk and requires:
- every repo module of the environment outside `OpenTargets*` is in the import closure of
  `PseudoRiemannian.lean` (so `lake build --wfail PseudoRiemannian` and `--imports` cover it),
  and none of its constants has `sorry` in its type or value. `--wfail` alone does not show this:
  it sees only the warning, which an elaborator can turn off (`warn.sorry`) with no `set_option`;
- every constant they declare is a theorem (a statement's auxiliary matchers excepted), public
  (Lean's private auxiliary proofs excepted), and no `OpenTargets*` module declares an instance,
  global or scoped (read from the module's instance entries, so `@[scoped instance]` and
  `attribute [scoped instance]` count);
- no statement depends on `sorry`: directly, through a non-host definition it unfolds to, or
  through a theorem of `OpenTargets*` whose value contains `sorry`. Lean moves a proof inside a
  statement (`⟨5, by sorry⟩`) into an auxiliary theorem `<target>._proof_N`, and a statement may
  mention another target (`Fin.cast one_eq_two`); both are hidden hypotheses. Library theorems
  are not followed, since the first requirement rejects a `sorry` in any of them;
- every theorem's axioms lie within `propext`, `Quot.sound`, `Classical.choice` and `sorryAx`;
- every target, that is every theorem but Lean's auxiliaries, is counted and has a docstring
  beginning with its status: `Open` (plain or bold) then `.` or `:`, as in `**Open.**`. An
  auxiliary has an internal name (`<target>._proof_N`, `<target>.match_1`), no source position,
  and a target as owner, and is mentioned by a constant written in the source or is `sorry`-free;
  so `theorem _hidden` and a theorem that `addDecl` names `real._proof_9` are targets;
- no `OpenTargets*` source contains `example`, which would state a target without a name, a meta
  command (`run_cmd`, `run_elab`, `run_meta`, `#eval`), which could declare one, or an option
  setter (`modifyScope`, `withOptions`, `setOption`), which could turn on `autoImplicit`;
- `formalization.yaml` exists and states their number ("number of open targets: N").
A command that a library module defines can still change an option for the rest of an
`OpenTargets` file (as `set_option autoImplicit true` would, binding a misspelt variable), and no
check sees options; such meta code is reviewed by hand.

Banned tokens (`docs/Standards.md` §1): `check-types.py --axioms`, which needs no toolchain,
rejects the keywords `axiom`, `set_option` and `native_decide` (and its spelling `decide +native`)
anywhere in the code of a repo `.lean` file (comments, string and character literals and `«…»`
identifiers are skipped), so no modifier, attribute or docstring before them hides them. A
string literal after an interpolating syntax (`s!`, `m!`, `f!`, `v!`, `throwError`,
`throwErrorAt <term>`, `trace[…]`, `aesop_trace[…]`: every one that Lean core, Lake and the
dependencies declare) is read as Lean reads it, with the code inside `{…}` scanned, so a `"` there
does not end it. The syntax is matched on the code before the literal with comments blanked, so a
comment between them is skipped and a keyword inside a comment does not count; the term of an
`…At` form may nest brackets to any depth. The keyword `interpolatedStr` is rejected too, so a
repo source cannot declare an interpolating syntax that the scanner does not know.

The environment checks reject an axiom that a macro or elaborator declares, and a constant whose
type or value contains `sorry` (which `--wfail` misses when the warning is off): `--imports` in the
repo modules of `PseudoRiemannian`, the Palomar run in those of `Challenge` (apart from
`Challenge` itself, whose proofs are `sorry`) and `Solution`, `--open-targets` in `OpenTargets`
and the library modules it reaches, and `--test-axioms` in the compiled test modules. The last reads
the `.olean` that `-o` writes for every test file `.github/workflows/lean.yml` compiles, without
importing it. Every `lake env lean` command of the workflow must compile one literal test file
with `-o` to that path, and no `.olean` (or `.olean.server`, `.olean.private` part) may be older
than its source (or its `.olean`). A test file that no CI step compiles (today
`tests/ReducedState.lean` and `tests/SelectionMass.lean`, open for the owner) is not checked.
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
# Mode K: the pin modules whose names the staged fork reuses; `Mathlib` imports them all.
FORBIDDEN = {"Mathlib", "Mathlib.Geometry.Manifold.VectorBundle.Riemannian",
             "Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric",
             "Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita"}
FORBIDDEN_PREFIX = "Mathlib.Geometry.Manifold.Riemannian."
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


# The tokens no repo source may contain as code: the owner bans (`docs/Standards.md` §1), with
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

DUMP = r"""
import MODULE
open Lean Meta

partial def ser : Expr → String
  | .bvar i => s!"#{i}"
  | .fvar _ => "FVAR"
  | .mvar _ => "MVAR"
  | .sort l => s!"(Sort {l})"
  | .const n ls => s!"({n} {ls})"
  | .app f a => s!"({ser f} {ser a})"
  | .lam _ t b bi => s!"(λ {repr bi} {ser t} {ser b})"
  | .forallE _ t b bi => s!"(Π {repr bi} {ser t} {ser b})"
  | .letE _ t v b nd => s!"(let {nd} {ser t} {ser v} {ser b})"
  | .lit (.natVal k) => s!"{k}"
  | .lit (.strVal s) => s!"{repr s}"
  | .mdata _ e => ser e
  | .proj s i e => s!"(proj {s} {i} {ser e})"

def trusted (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some idx => !(HOST_ROOTS.contains (env.header.moduleNames[idx.toNat]!.getRoot))

def kind : ConstantInfo → String
  | .defnInfo d => match d.safety with
    | .safe => "def" | .unsafe => "UNSAFE" | .partial => "PARTIAL"
  | .thmInfo _ => "thm" | .axiomInfo _ => "AXIOM" | .opaqueInfo _ => "OPAQUE"
  | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

#eval show MetaM Unit from do
  let env ← getEnv
  let roots : List Name := NAMES
  for m in env.header.moduleNames do IO.println s!"IMPORTED {m}"
  if let some idx := env.header.moduleNames.idxOf? `Challenge then
    for (n, ci) in env.constants.map₂.toList ++ env.constants.map₁.toList do
      if env.getModuleIdxFor? n == some idx && ci matches .thmInfo _ && !n.isInternal then
        IO.println s!"DECLARED {n}"
  let mut todo : Array Name := #[]
  let mut seen : NameSet := {}
  for n in roots do
    let some ci := env.find? n | IO.println s!"MISSING {n}"
    IO.println s!"THM {n} {ci.levelParams} :: {ser ci.type}"
    for c in ci.type.getUsedConstants do
      if trusted env c && !seen.contains c then seen := seen.insert c; todo := todo.push c
    if SOLUTION then
      IO.println s!"AXIOMS {n} {(← collectAxioms n).toList}"
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    let some ci := env.find? c | IO.println s!"MISSING {c}"
    let mut deps := ci.type.getUsedConstants
    let mut line := s!"CONST {c} {kind ci} {ci.levelParams} :: {ser ci.type}"
    if let .defnInfo d := ci then
      line := line ++ s!" := {ser d.value}"
      deps := deps ++ d.value.getUsedConstants
    IO.println line
    for d in deps do
      if trusted env d && !seen.contains d then seen := seen.insert d; todo := todo.push d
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


def dump(module: str, names: list[str], tmp: pathlib.Path) -> list[str]:
    return run_lean(module, (DUMP + DECLARED_AXIOMS).replace("MODULE", module)
                    .replace("HOST_ROOTS", host_roots())
                    .replace("NAMES", "[" + ", ".join(f"`{n}" for n in names) + "]")
                    .replace("SOLUTION", "true" if module == "Solution" else "false"), tmp)


def forbidden(module: str) -> bool:
    return module in FORBIDDEN or module.startswith(FORBIDDEN_PREFIX)


def open_target(module: str) -> bool:
    """An `OpenTargets*` module: its first name component, unquoted, starts with `OpenTargets`."""
    first = re.match(r"«([^»]*)»|[^.]+", module)
    return bool(first) and (first.group(1) or first.group()).startswith(OPEN_TARGETS)


def env_violations(module: str, lines: list[str]) -> list[str]:
    """The mode-K and open-target violations in the module list that a `DUMP` or `MODULES` run
    printed."""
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
    """The number of repo `.lean` files; each one whose import closure (read from the sources of
    the repo and of `.lake/packages`) reaches a forbidden module, and each one outside the open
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
    mode_k: dict[str, list[str] | None] = {}
    targets: dict[str, list[str] | None] = {}
    violations = [f"{m} imports {' -> '.join(c[1:])}" for m in sorted(repo)
                  if (c := chain(m, forbidden, mode_k))]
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
    """Fail closed: a missing source could conceal a transitive forbidden import."""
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


# A test file the CI compiles: `tests/<path>.lean` in the workflow; and the form of each compile,
# which writes the `.olean` that `--test-axioms` reads.
WORKFLOW_TEST = re.compile(r"\btests/([\w/]+)\.lean\b")
WORKFLOW_COMPILE = re.compile(r"-o \.lake/build/lib/lean/tests/([\w/]+)\.olean tests/\1\.lean\b")


def test_oleans(workflow: str) -> tuple[list[tuple[str, pathlib.Path]], list[str]]:
    """The compiled test modules to read, with their `.olean` (under `.lake/build/lib/lean`), and
    the failures: a `lake env lean` command of the workflow that does not compile one literal test
    file with `-o` to its `.olean`; a test file of the workflow, or one with an `.olean`, whose
    `.olean` is missing or older than its source; and an `.olean.server` or `.olean.private` older
    than its `.olean` (left by an earlier compile of a `module` file; `TEST_AXIOMS` would read
    it)."""
    build = HERE / ".lake" / "build" / "lib" / "lean"
    failures = [f"lean.yml:{i}: `lake env lean` without `-o .lake/build/lib/lean/tests/"
                f"<File>.olean tests/<File>.lean`, so --test-axioms cannot read what it compiles"
                for i, line in enumerate(workflow.splitlines(), 1)
                if "lake env lean" in line and not WORKFLOW_COMPILE.search(line)]
    listed = {f"tests/{m}.lean" for m in WORKFLOW_TEST.findall(workflow)}
    built = {str(o.relative_to(build).with_suffix(".lean"))
             for o in (build / "tests").rglob("*.olean")} if (build / "tests").is_dir() else set()
    modules = []
    for rel in sorted(listed | built):
        source, olean = HERE / rel, (build / rel).with_suffix(".olean")
        if not source.exists():
            if rel in listed:
                failures.append(f"{rel}: the workflow compiles it, but it does not exist")
            continue
        if not olean.exists():
            failures.append(f"{rel}: no {olean.relative_to(HERE)}; compile it with `-o` (CI does)")
        elif olean.stat().st_mtime < source.stat().st_mtime:
            failures.append(f"{rel}: {olean.relative_to(HERE)} is older than the source")
        elif (stale := [part for part in (olean.with_name(olean.name + ".server"),
                                          olean.with_name(olean.name + ".private"))
                        if part.exists() and part.stat().st_mtime < olean.stat().st_mtime]):
            failures += [f"{rel}: {part.relative_to(HERE)} is older than its .olean; delete it"
                         for part in stale]
        else:
            modules.append((module_name(pathlib.Path(rel).with_suffix("").parts), olean))
    return modules, failures


def test_axioms_main() -> int:
    """No axiom declared in a compiled test module (an elaborator can declare one without the
    keyword) and no constant there with `sorry` in its type or value (its warning can be off); run
    after the test steps of `.github/workflows/lean.yml`, which write the oleans."""
    workflow = HERE / ".github" / "workflows" / "lean.yml"
    if not workflow.exists():
        return report([f"{workflow.relative_to(HERE)} is missing; it lists the test files"])
    modules, failures = test_oleans(workflow.read_text(encoding="utf-8"))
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


def imports_main() -> int:
    """The mode-K and open-target import guard and the axiom declarations of the repo modules of
    `PseudoRiemannian`; run after `lake build PseudoRiemannian`."""
    sources = source_index()
    count, failures, unindexed = source_violations(sources)
    failures += unchecked_failures(unindexed)
    with tempfile.TemporaryDirectory() as tmp:
        lines = run_lean("PseudoRiemannian", (MODULES + DECLARED_AXIOMS)
                         .replace("MODULE", "PseudoRiemannian")
                         .replace("HOST_ROOTS", host_roots()), pathlib.Path(tmp))
    failures += env_violations("PseudoRiemannian", lines)
    failures += axiom_env_violations("PseudoRiemannian", lines, set(sources[1]))
    failures += sorry_env_violations("PseudoRiemannian", lines, set(sources[1]))
    if report(failures):
        return 1
    print(f"Mode K: none of {', '.join(sorted(FORBIDDEN))} or {FORBIDDEN_PREFIX}* is imported by "
          f"the {count} repo source files or among the "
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
    """The number of targets and the failures in an `OPEN_TARGETS_CHECK` run's output: mode K on
    its environment, every `BAD` line, a target whose docstring is missing or does not begin with
    its status (`OPEN_STATUS`), a missing final `CHECKED` line, and a target count that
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


def main() -> int:
    names = json.loads((HERE / "comparator.json").read_text(encoding="utf-8"))["theorem_names"]
    build = subprocess.run(["lake", "build", "Challenge", "Solution"], cwd=HERE,
                           capture_output=True, text=True)
    if build.returncode != 0:
        sys.exit(f"FAIL: lake build Challenge Solution\n{build.stdout[-3000:]}")
    with tempfile.TemporaryDirectory() as tmp:
        challenge = dump("Challenge", names, pathlib.Path(tmp))
        solution = dump("Solution", names, pathlib.Path(tmp))
    sources = source_index()
    _, failures, unindexed = source_violations(sources)
    failures += unchecked_failures(unindexed)
    failures += env_violations("Challenge", challenge) + env_violations("Solution", solution)
    failures += (axiom_env_violations("Challenge", challenge, set(sources[1]))
                 + axiom_env_violations("Solution", solution, set(sources[1])))
    failures += (sorry_env_violations("Challenge", challenge, set(sources[1]),
                                      lambda where: where == "Challenge")
                 + sorry_env_violations("Solution", solution, set(sources[1])))
    declared = {line.split()[1] for line in challenge if line.startswith("DECLARED ")}
    if declared != set(names):
        failures.append(f"comparator.json is not the set of theorems of Challenge: "
                        f"unlisted {sorted(declared - set(names))}, "
                        f"absent {sorted(set(names) - declared)}")
    shape = [line for line in challenge if line.startswith(("THM", "CONST", "MISSING"))]
    other = [line for line in solution if line.startswith(("THM", "CONST", "MISSING"))]
    for line in shape + other:
        if line.startswith("MISSING") or line.split()[2] in {"AXIOM", "OPAQUE", "PARTIAL",
                                                              "UNSAFE"}:
            failures.append(line[:200])
    for line in sorted(set(shape) ^ set(other))[:6]:
        failures.append(("only in Challenge: " if line in shape else "only in Solution: ")
                        + line[:300])
    for line in solution:
        if line.startswith("AXIOMS "):
            used = {a for a in line.split("[", 1)[1].rstrip("]").replace(" ", "").split(",") if a}
            if not used <= AXIOMS:
                failures.append(f"{line.split()[1]} uses {sorted(used - AXIOMS)}")
    if report(failures):
        return 1
    closure = sorted({line.split()[1] for line in shape if line.startswith("CONST")})
    print(f"{len(names)} theorems elaborate identically in Challenge and Solution; trusted closure "
          f"{len(closure)} constants: {', '.join(closure)}; Solution axioms within "
          f"{', '.join(sorted(AXIOMS))}")
    return 0


MODES = {"--imports": imports_main, "--axioms": axioms_main, "--test-axioms": test_axioms_main,
         "--open-targets": open_targets_main}

if __name__ == "__main__":
    if len(sys.argv) > 2 or (sys.argv[1:] and sys.argv[1] not in MODES):
        sys.exit(f"usage: check-types.py [{' | '.join(MODES)}]")
    sys.exit(MODES[sys.argv[1]]() if sys.argv[1:] else main())
