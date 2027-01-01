#!/usr/bin/env bash
# The namespaces under test/ that need TLC, or TLC and the kernel together. In
# `clojure -M:test` they print SKIP and pass. Here a SKIP is a failure, and so is
# a namespace of the list that did not run.
#
# kernel-gate-test reads this list as it reads the one of kernel-tests.sh.
# CLOJURE names the launcher (default: clojure).
set -euo pipefail
cd "$(dirname "$0")/.."

namespaces=(
  hive-domain.evidence-prove-live-test
  hive-domain.checker-tlc-live-test
  hive-domain.emit.tla-test
  hive-domain.lower.tla-operand-test
)

args=()
for ns in "${namespaces[@]}"; do args+=(-n "$ns"); done

log="${TLC_TESTS_LOG:-/tmp/tlc-tests.log}"
start=$(date +%s)
# TLC loads the operator classes tla-edn writes into classes/.
mkdir -p classes
"${CLOJURE:-clojure}" -J-Xmx2g -J-Dhive.kg.backend=datascript -J-Dhive.domain.kernel=required \
  -M:test:test-tla:test-kernel:recife-test "${args[@]}" 2>&1 | tee "$log"
echo "TLC tests: $(( $(date +%s) - start )) s wall"

if ! grep -Eq '^Ran [1-9][0-9]* tests' "$log"; then
  echo "the runner reported 0 tests (or no summary)" >&2
  exit 1
fi
if grep -q 'SKIP' "$log"; then
  echo "a test was skipped: a tool is not on the classpath" >&2
  exit 1
fi
for ns in "${namespaces[@]}"; do
  if ! grep -q "^Testing $ns\$" "$log"; then
    echo "namespace $ns did not run" >&2
    exit 1
  fi
done
