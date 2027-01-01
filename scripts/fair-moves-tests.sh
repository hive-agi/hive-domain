#!/usr/bin/env bash
# scripts/fair-moves-tests.sh -n hive-domain.fair-moves-tlc-test
#
# Runs each test of that namespace in a JVM of its own.
#
# The two tests make about 290 TLC runs together. In one JVM with -Xmx2g, after three
# other namespaces, the second test was killed (exit 137) in a container of 4 GB. Every
# run loads classes, and -Xmx sets no limit for those. The tests share nothing, so
# they can be split. Heap and metaspace together stay below 3 GB, the smallest
# container this job gets, and a JVM that runs out of either one stops at once: a test
# must not take an OutOfMemoryError for an answer of TLC.
#
# A test of the list that does not run is a failure, not a pass. A new test in that
# namespace runs only when its name is added to the list below.
set -euo pipefail
cd "$(dirname "$0")/.."

# The workflow passes the namespace, as it does for every other one of test-recife:
# hive-domain.kernel-gate-test reads there what is run.
if [ "${1:-}" != -n ] || [ -z "${2:-}" ] || [ "$#" -ne 2 ]; then
  echo "usage: $0 -n hive-domain.fair-moves-tlc-test" >&2
  exit 2
fi
ns=$2
tests=(a-machine-that-never-stops-is-refuted-every-time
       random-fair-machines-get-the-answer-of-the-explorer)

log=$(mktemp)
# The peak is that of the whole container and counts file cache too. It is printed
# after a kill as well.
finish() {
  rm -f "$log"
  if [ -r /sys/fs/cgroup/memory.peak ]; then
    echo "peak memory of the container: $(($(cat /sys/fs/cgroup/memory.peak) / 1048576)) MB"
  fi
}
trap finish EXIT

# tla-edn writes its operator classes into classes/, which TLC loads from the classpath.
mkdir -p classes

for test in "${tests[@]}"; do
  echo "== $ns/$test"
  "${CLOJURE:-clojure}" -J-Xmx1g -J-XX:MaxMetaspaceSize=1536m -J-XX:+ExitOnOutOfMemoryError \
    -M:test:test-tla:recife-test -d test-recife -n "$ns" -v "$ns/$test" 2>&1 | tee "$log"
  if ! grep -Eq '^Ran 1 tests containing [1-9][0-9]* assertions' "$log"; then
    echo "$ns/$test did not run" >&2
    exit 1
  fi
done
