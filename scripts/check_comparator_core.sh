#!/usr/bin/env bash
# Copyright (c) 2026 Matteo Cipollina. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Matteo Cipollina
#
# Provenance gate for the comparator core: regenerate, from the library's source, the imports, the
# shared blocks and the row sections of comparator/Challenge.lean, the imports of
# comparator/Solution.lean, the theorem names of comparator/config.json and the kernel census, and
# diff against the committed files (exit 1 on any difference; a kernel row that grew is named).
# `--update` rewrites the committed files instead; CI never passes it. The extractor runs with the
# library's leanOptions (lakefile.toml).
#
# Not part of the comparator CI job: that job must not compile anything outside the judge's
# sandbox. The ordinary CI job runs it after `lake build PseudoRiemannian`.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
opts=$(awk '/^\[leanOptions\]/{b=1;next} /^\[/{b=0} b && /=/{
  gsub(/[ "]/, ""); print "-D" $0}' lakefile.toml)
# shellcheck disable=SC2086
COMPARATOR_CORE_OUT="$tmp" lake env lean $opts scripts/comparator_core.lean > "$tmp/log" 2>&1 || {
  echo "FAIL: scripts/comparator_core.lean did not run"; cat "$tmp/log"; exit 1; }
grep -v "^comparator core:" "$tmp/log" || true
python3 scripts/comparator_core_diff.py "$tmp" "$@"
