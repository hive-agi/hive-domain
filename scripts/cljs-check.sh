#!/usr/bin/env bash
# The ClojureScript compile gate: runs the :cljs-check alias COLD and classifies
# every compiler warning with scripts/cljs-warnings.sh. The compiler exits 0 on
# "Use of undeclared Var", which is a run-time failure in ClojureScript, so a
# warning in this repository fails the gate, and a dependency warning fails it
# unless scripts/cljs-known-dependency-warnings.txt lists it with its issue.
#
# COLD BY CONSTRUCTION: a namespace the compiler does not recompile prints no
# warning, so a warm run proves nothing. The output directory is removed, and
# the compiler gets a fresh AOT cache: its user.home is a new temporary
# directory, removed on exit. (:aot-cache false was measured too: it prints the
# same warnings but locates them under the relative .cljs_node_repl/, where a
# dependency warning cannot be told from one of this repository.)
#
# CLJ names the launcher (default: clojure); it must accept -J options, as
# clojure and hive-clj do.
set -uo pipefail
cd "$(dirname "$0")/.."

home=$(mktemp -d)
trap 'rm -rf "$home"' EXIT

rm -rf .cljs_node_repl target/cljs-smoke.js
out=$(${CLJ:-clojure} "-J-Duser.home=$home" -M:cljs-check 2>&1)
status=$?
printf '%s\n' "$out"
if [ "$status" -ne 0 ]; then
  echo "cljs-check: FAILED: the compiler exited $status"
  exit "$status"
fi
printf '%s\n' "$out" | scripts/cljs-warnings.sh . scripts/cljs-known-dependency-warnings.txt
