#!/usr/bin/env bash
# The tests of one emitter module against the core of this tree:
#
#   scripts/emitter-tests.sh js        modules/emit-js, alias :emit-js
#   scripts/emitter-tests.sh elm       modules/emit-elm, alias :emit-elm
#
# On a workstation without the tools of the language a live test prints a SKIP
# line and passes. Here that is a failure: a gate that was not run proves nothing.
# So is a run of 0 tests, which `-d` with a wrong directory gives.
#
# CLOJURE names the launcher (default: clojure).
set -euo pipefail
cd "$(dirname "$0")/.."

language="${1:?usage: scripts/emitter-tests.sh <language>}"
module="modules/emit-$language"
[ -d "$module/test" ] || { echo "no such module: $module" >&2; exit 2; }

log=$(mktemp)
trap 'rm -f "$log"' EXIT
"${CLOJURE:-clojure}" -J-Xmx2g -M:test:"emit-$language" -d "$module/test" 2>&1 | tee "$log"

if ! grep -Eq '^Ran [1-9][0-9]* tests' "$log"; then
  echo "emitter-tests: $module reported 0 tests (or no summary)" >&2
  exit 1
fi
if grep -q '^SKIP' "$log"; then
  echo "emitter-tests: a live test of $module was skipped: a tool is not on PATH" >&2
  exit 1
fi
