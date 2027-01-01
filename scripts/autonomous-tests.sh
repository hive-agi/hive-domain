#!/usr/bin/env bash
# The tests of hive-domain.autonomous, with the released autonomous library.
# The main suite runs without that library, because hive-domain does not depend
# on it, so these have an alias and a directory of their own. test.yml,
# staging-gate.yml and release.yml all run this script. A run that reports 0
# tests is a failure, not a pass.
set -euo pipefail

cd "$(dirname "$0")/.."

log=$(mktemp)
trap 'rm -f "$log"' EXIT
clojure -M:test:test-autonomous -d test-autonomous 2>&1 | tee "$log"
if ! grep -Eq '^Ran [1-9][0-9]* tests' "$log"; then
  echo "the runner reported 0 tests (or no summary)" >&2
  exit 1
fi
