#!/usr/bin/env bash
# The ^:kernel tests every gate runs: test.yml (pull requests), staging-gate.yml
# (push to staging) and release.yml (push to main, before Deploy). One list, so
# the three cannot drift apart.
#
# A kernel test that finds no kernel calls hive-domain.kernel-skip/skip!. With
# the kernel jars on the classpath, or -Dhive.domain.kernel=required (passed
# here), that is a test FAILURE, so the runner exits non-zero: no SKIP line
# can slip past as text. As a second guard the run must report at least one
# test and every namespace below must appear in the log.
#
# Run in the gates (measured 2026-12-14, -Xmx3g, warm kernel, seconds):
#   tools-test, proof-ansatz-live-test (11 kernel tests, ~9 s),
#   evidence-live-test (2 s), bootstrap-test (17 s), refine-lower-test,
#   rule-premises-snapshot-test, lower-inductive-live-test (4 tests, ~62 s),
#   lowering-agreement-live-test (8 tests, ~10 s), proto-behaviour-test (7 s),
#   kernel-skip-test; joint-induction-test, inductive-fragment-test,
#   obligation-id-test and typed-lowering-test (2026-12-22, ~50 s together).
# kernel-gate-test, part of `clojure -M:test`, fails when a namespace with a
# kernel test is neither in this list nor in :kernel-slow.
# The slow kernel namespaces run in the kernel-slow job of the same workflows
# (scripts/kernel-suite.sh slow, alias :kernel-slow; doc/kernel-suite.md):
#   examples-outbound-test, examples-todo-live-test, examples-todo-test,
#   checker-ansatz-live-test, examples-caixa-live-test, domain-index-test,
#   examples-parcela-live-test.
# evidence-prove-live-test needs TLC as well: scripts/tlc-tests.sh runs it.
set -euo pipefail

namespaces=(
  hive-domain.kernel-skip-test
  hive-domain.tools-test
  hive-domain.proof-ansatz-live-test
  hive-domain.evidence-live-test
  hive-domain.liveness-test
  hive-domain.liveness-ownership-test
  hive-domain.liveness-graph-test
  hive-domain.liveness-refusal-test
  hive-domain.bootstrap-test
  hive-domain.refine-lower-test
  hive-domain.refine-proven-live-test
  hive-domain.refine-field-test
  hive-domain.rule-premises-snapshot-test
  hive-domain.lower-inductive-live-test
  hive-domain.lowering-agreement-live-test
  hive-domain.expr-collection-test
  hive-domain.proto-behaviour-test
  hive-domain.joint-induction-test
  hive-domain.inductive-fragment-test
  hive-domain.obligation-id-test
  hive-domain.evidence-ownership-test
  hive-domain.typed-lowering-test
  hive-domain.own-registry-test
  hive-domain.compat-ansatz-live-test
  hive-domain.law-role-live-test
  hive-domain.bool-term-test
  hive-domain.enum-coverage-live-test
  hive-domain.stage-test
  hive-domain.examples-todo-n-test
)

args=()
for ns in "${namespaces[@]}"; do args+=(-n "$ns"); done

log="${KERNEL_TESTS_LOG:-/tmp/kernel-tests.log}"
start=$(date +%s)
# 2 GB of heap, because one of the CI runners gives a job 3 GB in all: a 3 GB
# heap plus the memory outside it was killed there (exit 137, no failing test).
"${CLOJURE:-clojure}" -J-Xmx2g -J-Dhive.kg.backend=datascript -J-Dhive.domain.kernel=required \
  -M:test:test-tla:test-kernel "${args[@]}" 2>&1 | tee "$log"
echo "kernel tests: $(( $(date +%s) - start )) s wall"

if ! grep -Eq '^Ran [1-9][0-9]* tests' "$log"; then
  echo "the runner reported 0 tests (or no summary): the kernel namespaces did not run" >&2
  exit 1
fi
for ns in "${namespaces[@]}"; do
  if ! grep -q "^Testing $ns\$" "$log"; then
    echo "namespace $ns did not run" >&2
    exit 1
  fi
done
