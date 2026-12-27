# The kernel test suite in two halves

The whole test suite on the kernel classpath (`:test:test-tla:test-kernel`) did
not finish cold on our workstation: on 2026-12-14 one -Xmx3g JVM stopped at
1813 s with 47 of 86 namespaces done. Two aliases now split it so that each half
finishes in one cold JVM:

| alias | namespaces | what |
|---|---|---|
| `:kernel-fast` | every test namespace under `test/` except the 7 below | `-r` regex, so a new namespace lands here by default |
| `:kernel-slow` | examples-outbound-test, examples-todo-live-test, examples-todo-test, checker-ansatz-live-test, examples-caixa-live-test, domain-index-test, examples-parcela-live-test | every namespace that took 100 s or more |

```bash
scripts/kernel-suite.sh          # both halves, one cold JVM each, fast first
scripts/kernel-suite.sh fast     # or: clojure -J-Xmx3g -J-Dhive.domain.kernel=required -M:test:test-tla:test-kernel:kernel-fast
scripts/kernel-suite.sh slow     # or: clojure -J-Xmx2g -J-Dhive.domain.kernel=required -M:test:test-tla:test-kernel:kernel-slow
scripts/kernel-suite.sh check    # only: do the two aliases partition test/?
```

The script refuses to run when a test namespace is in both halves or in
neither, and fails when a half reports 0 tests or a namespace of the half does
not appear in its log. With `-Dhive.domain.kernel=required` a kernel test that
finds no kernel is a failure (`hive-domain.kernel-skip`).

## Measured (2026-12-19, a workstation with 22 cores)

Each half in a fresh JVM, `-Xmx3g -Dhive.kg.backend=datascript
-Dhive.domain.kernel=required`, run through the cognitect runner with the
alias's own options. Peak heap is used heap sampled every 200 ms. JVM start and
classpath resolution are not included (a few seconds with a warm `.cpcache`).

| alias | wall | tests | assertions | failures | peak heap |
|---|---|---|---|---|---|
| `:kernel-fast` | 825 s (13.8 min) | 1160 | 13069 | 0 | 2.6 GB of 3 GB |
| `:kernel-slow` | 1271 s (21.2 min) | 33 | 1601 | 0 | 2.8 GB of 3 GB |

Per namespace, the slow half (one JVM per namespace group, 2026-12-19 survey):

| namespace | wall | tests | peak heap |
|---|---|---|---|
| examples-outbound-test | 254 s | 10 | 1.6 GB |
| examples-todo-live-test | 234 s | 5 | 2.3 GB |
| examples-todo-test | 204 s | 7 | 1.7 GB |
| checker-ansatz-live-test | 203 s | 2 | 1.9 GB |
| examples-caixa-live-test | 108 s | 2 | 1.0 GB |
| domain-index-test | 106 s | 5 | 0.9 GB |
| examples-parcela-live-test | 100 s | 2 | 1.6 GB |

The slowest of the fast half: boundary-test 97 s, case-export-test 75 s,
lower-inductive-live-test 73 s, emit-recife-test 72 s, examples-refine-test
67 s, checker-test 48 s. The heap the suite keeps alive grows as kernel suites
install declarations (about 1.0 GB live after GC late in a run); 3 GB holds
both halves, 2 GB is not enough for a whole run (doc/reference.md, Heap).

## CI

Every namespace runs in CI. The `kernel-slow` job of `test.yml` (pull
requests), `staging-gate.yml` (push to staging) and `release.yml` (push to
main; the release job `needs` it) runs `scripts/kernel-suite.sh check slow` in
parallel with the main job. The main job keeps `clojure -M:test` (every
namespace, kernel tests SKIP) and `scripts/kernel-tests.sh` (the short kernel
list, SKIP forbidden).

The whole suite is 1193 tests, 14670 assertions, 0 failures (1160 + 33), about
35 minutes of wall time in two JVMs. The two halves are independent and can run
at the same time on a machine with room for two 3 GB heaps.

A first `:kernel-slow` run on 2026-12-19 was killed by the host's global OOM
killer (kernel log: `global_oom`, swap exhausted by other processes) during
examples-todo-live-test; the JVM was inside its 3 GB heap. The numbers above are
from the rerun.

Since 2026-12-25 the script gives the slow half 2 GB of heap, not 3. One CI
runner has 3 GB for the whole container and killed the 3 GB JVM (exit 137) in
examples-todo-live-test. The 2.8 GB above is a peak that includes garbage: about
1.0 GB is live after GC, so 2 GB leaves room. The fast half keeps 3 GB.
