#!/usr/bin/env python3
# Copyright (c) 2026 Matteo Cipollina. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Matteo Cipollina
"""Check the shape of the comparator files, with no toolchain.

The comparator judge compares the exported environments of `comparator.Challenge` and
`comparator.Solution`, and that is the check that counts; `scripts/check_shared_constants.sh`
replicates it, and `scripts/check_comparator_core.sh` holds the Challenge's text to the library's.
This script is the cheap local check of what neither of those sees:

* `config.json` names the two modules, certifies exactly the rows of `core.txt` and Lean's
  abstracted proofs (`…._proof_<n>`) of the copied definitions, permits exactly `propext`,
  `Quot.sound` and `Classical.choice`, and has no definition holes;
* the Challenge (`Challenge.lean` and the mirrors under `Challenge/`) imports Mathlib and its own
  mirrors only, and contains exactly one `sorry` per row, each as the whole proof of a statement
  (`:=` then `sorry` on the next line), so no definition is `sorry`-backed;
* `Challenge.lean` and `Solution.lean` declare nothing: the first imports the mirrors, the second
  the library modules that contain the rows.
"""
import json
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
IMPORT = re.compile(r"^(?:public )?import (\S+)$")


def strip_comments(text: str) -> str:
    """Remove `--` line comments and (nested) `/- … -/` block comments."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def core_rows() -> list[str]:
    """The names under `== rows` in `core.txt`."""
    rows, group = [], None
    for line in (HERE / "core.txt").read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("== "):
            group = line
        elif group == "== rows":
            rows.append(line)
    return rows


def imports_and_rest(code: str) -> tuple[list[str], list[str]]:
    """The imported modules of a source (comments removed) and its other non-blank lines."""
    imports, rest = [], []
    for line in code.splitlines():
        line = line.strip()
        if not line or line == "module":
            continue
        m = IMPORT.match(line)
        if m:
            imports.append(m.group(1))
        else:
            rest.append(line)
    return imports, rest


def main() -> int:
    failures = []
    config = json.loads((HERE / "config.json").read_text(encoding="utf-8"))
    if config.get("challenge_module") != "comparator.Challenge":
        failures.append("config.json: challenge_module is not comparator.Challenge")
    if config.get("solution_module") != "comparator.Solution":
        failures.append("config.json: solution_module is not comparator.Solution")
    if config.get("permitted_axioms") != AXIOMS:
        failures.append(f"config.json: permitted_axioms is not {AXIOMS}")
    if config.get("definition_names"):
        failures.append("config.json: definition holes (definition_names) are never used")
    names = config.get("theorem_names", [])
    rows = core_rows()
    if names[:len(rows)] != rows:
        failures.append("config.json: theorem_names does not begin with the rows of core.txt")
    extra = [n for n in names[len(rows):] if not re.search(r"\._proof_\d+$", n)]
    if extra:
        failures.append(f"config.json: theorem names that are neither rows nor abstracted proofs: "
                        f"{extra[:5]}")
    if len(set(names)) != len(names):
        failures.append("config.json: a theorem is named twice")

    files = [HERE / "Challenge.lean", *sorted((HERE / "Challenge").rglob("*.lean"))]
    sorries = 0
    for path in files:
        code = strip_comments(path.read_text(encoding="utf-8"))
        imports, rest = imports_and_rest(code)
        for m in imports:
            if not (m == "Mathlib" or m.startswith("Mathlib.") or
                    m.startswith("comparator.Challenge.")):
                failures.append(f"{path.relative_to(HERE)} imports {m}: the Challenge imports "
                                f"Mathlib and its own mirrors only")
        if path.name == "Challenge.lean" and path.parent == HERE and rest:
            failures.append(f"Challenge.lean declares something: {rest[0]}")
        found = len(re.findall(r"\bsorry\b", code))
        placed = len(re.findall(r":=\n  sorry\n", code))
        if found != placed:
            failures.append(f"{path.relative_to(HERE)}: a `sorry` that is not the whole proof of "
                            f"a statement")
        sorries += found
    if sorries != len(rows):
        failures.append(f"the Challenge has {sorries} `sorry` for {len(rows)} rows")

    code = strip_comments((HERE / "Solution.lean").read_text(encoding="utf-8"))
    imports, rest = imports_and_rest(code)
    if rest:
        failures.append(f"Solution.lean declares something: {rest[0]}")
    for m in imports:
        if not m.startswith("PseudoRiemannian."):
            failures.append(f"Solution.lean imports {m}, not a library module")

    for f in failures:
        print(f"FAIL: {f}", file=sys.stderr)
    if failures:
        return 1
    print(f"{len(names)} theorem names ({len(rows)} rows, {len(names) - len(rows)} abstracted "
          f"proofs); {len(files)} Challenge files, {sorries} sorry placeholders; Solution.lean "
          f"imports {len(imports)} library modules and declares nothing")
    return 0


if __name__ == "__main__":
    sys.exit(main())
