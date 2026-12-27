#!/usr/bin/env bash
# The WHOLE test suite against the real kernel, in the two halves deps.edn
# declares: :kernel-fast (every test namespace but the slow ones) and
# :kernel-slow (the namespaces that took 100 s or more). Each half is its own cold
# JVM: 3 GB of heap for the fast half, 2 GB for the slow one, because CI may put
# that job on a runner with 3 GB in all. Measurements are in doc/kernel-suite.md.
#
#   scripts/kernel-suite.sh            both halves, fast first
#   scripts/kernel-suite.sh fast       only :kernel-fast
#   scripts/kernel-suite.sh slow       only :kernel-slow (CI's kernel-slow job)
#   scripts/kernel-suite.sh check      only the partition check below
#
# A kernel test that finds no kernel fails (-Dhive.domain.kernel=required, see
# hive-domain.kernel-skip). Guards, so no namespace can drop out silently:
# - before anything runs, the two aliases must partition the test namespaces
#   under test/ (each in exactly one half);
# - each half must report at least one test, and every namespace of the half
#   must appear in its log.
set -euo pipefail

cd "$(dirname "$0")/.."

if [ "$#" -eq 0 ]; then halves=(fast slow); else halves=("$@"); fi
logdir="${KERNEL_SUITE_LOGDIR:-/tmp}"
clj="${CLOJURE:-clojure}"

all=$(find test -name '*.clj' -o -name '*.cljc' | sort | while read -r f; do
        awk '/^\(ns /{print $2; exit}' "$f"
      done | grep -E -- '-test$' | sort -u)

# "fast <ns>" / "slow <ns>" for every namespace, read from the two aliases.
split=$(KERNEL_SUITE_NSES="$all" "$clj" -M -e '
(let [a    (:aliases (clojure.edn/read-string (slurp "deps.edn")))
      re   (re-pattern (nth (get-in a [:kernel-fast :main-opts]) 3))
      slow (set (map second (filter (comp #{"-n"} first)
                                    (partition 2 (drop 2 (get-in a [:kernel-slow :main-opts]))))))]
  (doseq [n (clojure.string/split-lines (System/getenv "KERNEL_SUITE_NSES"))]
    (when (re-matches re n) (println "fast" n))
    (when (slow n) (println "slow" n))))')

fast=$(awk '$1=="fast"{print $2}' <<< "$split" | sort -u)
slow=$(awk '$1=="slow"{print $2}' <<< "$split" | sort -u)
both=$(comm -12 <(echo "$fast") <(echo "$slow"))
neither=$(comm -23 <(echo "$all") <(printf '%s\n%s\n' "$fast" "$slow" | sort -u))
if [ -n "$both" ] || [ -n "$neither" ]; then
  echo "the :kernel-fast and :kernel-slow aliases do not partition the test namespaces" >&2
  [ -z "$both" ] || echo "in both: $both" >&2
  [ -z "$neither" ] || echo "in neither: $neither" >&2
  exit 1
fi
echo "kernel aliases: $(wc -l <<< "$fast") fast + $(wc -l <<< "$slow") slow = $(wc -l <<< "$all") test namespaces"

for half in "${halves[@]}"; do
  case "$half" in
    check) continue ;;
    fast) expected="$fast" heap=3g ;;
    slow) expected="$slow" heap=2g ;;
    *) echo "unknown half '$half' (fast or slow)" >&2; exit 2 ;;
  esac
  log="$logdir/kernel-$half.log"
  start=$(date +%s)
  "$clj" -J-Xmx"$heap" -J-Dhive.kg.backend=datascript -J-Dhive.domain.kernel=required \
    -M:test:test-tla:test-kernel:kernel-"$half" 2>&1 | tee "$log"
  echo "kernel-$half: $(( $(date +%s) - start )) s wall"
  if ! grep -Eq '^Ran [1-9][0-9]* tests' "$log"; then
    echo "kernel-$half reported 0 tests (or no summary)" >&2
    exit 1
  fi
  for ns in $expected; do
    if ! grep -q "^Testing $ns\$" "$log"; then
      echo "kernel-$half: namespace $ns did not run" >&2
      exit 1
    fi
  done
done
