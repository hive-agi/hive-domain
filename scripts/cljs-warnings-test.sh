#!/usr/bin/env bash
# Exits non-zero when scripts/cljs-warnings.sh classifies a canned compiler
# output wrongly. No compiler runs: the output is written here.
set -uo pipefail
cd "$(dirname "$0")"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
root="$work/repo"
mkdir -p "$root/src/hive_domain"
# The list under test is its own fixture, so the live list can shrink to nothing.
cat >"$work/known.txt" <<'KNOWN'
hive_spi/schema/typed.cljc|No such namespace: typed.clojure|hive-spi|T-1
hive_dsl/result.cljc|No such namespace: clojure.lang|hive-dsl|T-1
hive_dsl/result.cljc|Use of undeclared Var clojure.lang/IObj|hive-dsl|T-1
KNOWN

cache=/tmp/cold-home/.cljs/.aot_cache/1.12.145
spi="$cache/BF6E77B/hive_spi/schema/typed.cljc"
dsl="$cache/2D98BF3/hive_dsl/result.cljc"
typed='No such namespace: typed.clojure, could not locate typed/clojure.cljs, typed/clojure.cljc, or JavaScript source providing "typed.clojure"'
lang='No such namespace: clojure.lang, could not locate clojure/lang.cljs, clojure/lang.cljc, or JavaScript source providing "clojure.lang"'
iobj='Use of undeclared Var clojure.lang/IObj'

# The 8 warnings a cold compile printed on 2026-12-04.
real8="WARNING: $typed at line 170 $spi
WARNING: $typed at line 174 $spi
WARNING: $typed at line 174 $spi
WARNING: $typed at line 177 $spi
WARNING: $lang at line 210 $dsl
WARNING: $iobj at line 210 $dsl
WARNING: $lang at line 210 $dsl
WARNING: $iobj at line 210 $dsl"

fail=0
check() { # NAME EXPECTED(pass|fail) LAST-LINE-PATTERN INPUT [KNOWN]
  local name=$1 expected=$2 pattern=$3 input=$4 known=${5:-$work/known.txt}
  local out status got
  out=$(printf '%s\n' "$input" | ./cljs-warnings.sh "$root" "$known" 2>&1)
  status=$?
  if [ "$status" -eq 0 ]; then got=pass; else got=fail; fi
  if [ "$got" = "$expected" ] && printf '%s\n' "$out" | tail -n 1 | grep -qE -- "$pattern"; then
    echo "ok   $name -> $got: $(printf '%s\n' "$out" | tail -n 1)"
  else
    echo "FAIL $name -> exit $status, expected $expected matching /$pattern/; output:"
    printf '%s\n' "$out" | sed 's/^/       /'
    fail=1
  fi
}

# A known list with no entries, for the run without warnings.
grep '^#' cljs-known-dependency-warnings.txt >"$work/empty.txt"

check "no warning, empty list" pass \
  '^cljs-check: 0 warning\(s\) in this repository; 0 known dependency warning\(s\) \(0 distinct\)$' \
  "Compiling hive-domain.examples.bazaar" "$work/empty.txt"

check "the 8 real dependency warnings, 3 entries" pass \
  '^cljs-check: 0 warning\(s\) in this repository; 8 known dependency warning\(s\) \(3 distinct\)$' \
  "$real8"

check "the 8 real warnings and one in src/hive_domain/values.cljc" fail \
  '^cljs-check: FAILED: 1 warning\(s\) in this repository' \
  "$real8
WARNING: Use of undeclared Var hive-domain.values/nope at line 12 $root/src/hive_domain/values.cljc"

check "a relative path is this repository's" fail \
  '^cljs-check: FAILED: 1 warning\(s\) in this repository' \
  "$real8
WARNING: Use of undeclared Var hive-domain.values/nope at line 12 src/hive_domain/values.cljc"

check "an unknown dependency warning" fail \
  '^cljs-check: FAILED: 0 warning\(s\) in this repository \(0 without a location\); 1 unknown dependency' \
  "$real8
WARNING: Use of undeclared Var other.lib/thing at line 3 $cache/AAAAAAA/other_lib/core.cljc"

check "a WARNING line with no location" fail \
  '^cljs-check: FAILED: 1 warning\(s\) in this repository \(1 without a location\)' \
  "$real8
WARNING: something went wrong"

closure=com.google.javascript.jscomp.jarjar.com.google.protobuf.UnsafeUtil
check "what Java 24 says about the Closure compiler" pass \
  '^cljs-check: 0 warning\(s\) in this repository; 0 known' \
  "WARNING: A terminally deprecated method in sun.misc.Unsafe has been called
WARNING: sun.misc.Unsafe::arrayBaseOffset has been called by $closure (file:/m2/closure-compiler.jar)
WARNING: Please consider reporting this to the maintainers of class $closure
WARNING: sun.misc.Unsafe::arrayBaseOffset will be removed in a future release" "$work/empty.txt"

check "the same from another library" fail \
  '^cljs-check: FAILED: 1 warning\(s\) in this repository \(1 without a location\)' \
  "WARNING: sun.misc.Unsafe::arrayBaseOffset has been called by other.Lib (file:/m2/other.jar)" "$work/empty.txt"

printf '%s\n' 'hive_foo/gone.cljc|No such namespace: fixed.long.ago|hive-foo|00000000000000-00000000' \
  >>"$work/stale.txt"
cat "$work/known.txt" >>"$work/stale.txt"
check "a stale entry" fail \
  '^cljs-check: FAILED: 0 warning\(s\) in this repository \(0 without a location\); 0 unknown dependency warning\(s\); 1 stale' \
  "$real8" "$work/stale.txt"

check "a missing known file" fail \
  "^cljs-check: FAILED: known dependency warning list '.*' is missing$" \
  "$real8" "$work/no-such-file.txt"

exit $fail
