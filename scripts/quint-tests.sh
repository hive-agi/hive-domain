#!/usr/bin/env bash
# The test namespaces that need Quint: HIVE_QUINT, or quint on PATH. In
# `clojure -M:test` they print SKIP and pass. Here a SKIP is a failure, and so is
# a namespace of the list that did not run. protoc must be on PATH.
#
# CLOJURE names the launcher (default: clojure).
set -euo pipefail
cd "$(dirname "$0")/.."

namespaces=(
  hive-domain.adapter.quint-proto-test
  hive-domain.behaviour-quint-live-test
  hive-domain.workspace-behaviour-test
)

args=()
for ns in "${namespaces[@]}"; do args+=(-n "$ns"); done

log="${QUINT_TESTS_LOG:-/tmp/quint-tests.log}"
start=$(date +%s)
"${CLOJURE:-clojure}" -J-Xmx2g -M:test "${args[@]}" 2>&1 | tee "$log"
echo "Quint tests: $(( $(date +%s) - start )) s wall"

if ! grep -Eq '^Ran [1-9][0-9]* tests' "$log"; then
  echo "the runner reported 0 tests (or no summary)" >&2
  exit 1
fi
if grep -q 'SKIP' "$log"; then
  echo "a test was skipped: Quint was not found" >&2
  exit 1
fi
for ns in "${namespaces[@]}"; do
  if ! grep -q "^Testing $ns\$" "$log"; then
    echo "namespace $ns did not run" >&2
    exit 1
  fi
done
