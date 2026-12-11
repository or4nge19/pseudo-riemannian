#!/usr/bin/env bash
# Copyright (c) 2026 Matteo Cipollina. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Matteo Cipollina
#
# The judge's comparison, replicated locally: from the types of the theorems of
# comparator/config.json, walk every used constant transitively, by name (those theorems by type
# only, everything else whole, continuing through values), under `import Challenge` and under
# `import Solution`, and diff the digests. Any difference is one the comparator judge rejects.
# `scripts/shared_constants.lean` is the walker; run after `lake build Challenge Solution`.
#
# Not part of the comparator CI job, which must not compile `Solution` outside the judge's sandbox
# (.github/workflows/comparator.yml); the ordinary CI job runs it.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for side in Challenge Solution; do
  { echo "import comparator.$side"; cat scripts/shared_constants.lean; } > "$tmp/$side.lean"
  SHARED_CONSTANTS_OUT="$tmp/$side.txt" lake env lean "$tmp/$side.lean" > "$tmp/$side.log" 2>&1 || {
    echo "FAIL: the constant walk did not run under import $side"; cat "$tmp/$side.log"; exit 1; }
done
if grep -q $'\tMISSING' "$tmp/Challenge.txt" "$tmp/Solution.txt"; then
  echo "FAIL: constants reached on one side are missing"
  grep -h $'\tMISSING' "$tmp/Challenge.txt" "$tmp/Solution.txt" | head -40
  exit 1
fi
if diff -q "$tmp/Challenge.txt" "$tmp/Solution.txt" > /dev/null; then
  echo "shared constants identical: $(wc -l < "$tmp/Challenge.txt" | tr -d ' ') constants" \
    "reached, $(grep -c $'\ttarget\t' "$tmp/Challenge.txt") theorems by type"
else
  echo "FAIL: the constants reached from the certified statements differ between Challenge and" \
    "Solution"
  diff "$tmp/Challenge.txt" "$tmp/Solution.txt" | head -60
  exit 1
fi
