#!/usr/bin/env bash
# Exits non-zero when scripts/release-version.sh answers a case wrongly.
set -uo pipefail
cd "$(dirname "$0")"

fail=0
check() { # expected VERSION TAG...
  local expected=$1; shift
  local actual
  actual=$(./release-version.sh "$@" 2>/dev/null)
  if [ "$actual" = "$expected" ]; then
    echo "ok   $* -> $actual"
  else
    echo "FAIL $* -> ${actual:-<nothing>}, expected $expected"
    fail=1
  fi
}

check 0.3.0  0.3.0  v0.2.23 v0.2.24
check 0.3.1  0.3.0  v0.2.24 v0.3.0
check 0.3.5  0.3.0  v0.3.0 v0.3.4
check 0.2.25 0.2.15 v0.2.15 v0.2.24
check 0.3.0  0.3.0

# A tag that is not vMAJOR.MINOR.PATCH is ignored, never read.
check 0.3.0  0.3.0  vfoo
check 0.3.0  0.3.0  v0.3.0-rc1
check 0.3.1  0.3.0  v0.3.0 v0.3.0-rc1 v0.4
check 0.3.0  0.3.0  v0.2.08

# A VERSION that is not MAJOR.MINOR.PATCH is refused: exit non-zero, nothing
# on stdout, one stderr line naming the value.
refused() { # VERSION TAG...
  local out err status
  err=$(mktemp)
  out=$(./release-version.sh "$@" 2>"$err")
  status=$?
  if [ "$status" -ne 0 ] && [ -z "$out" ] && [ "$(wc -l <"$err")" -eq 1 ] \
     && grep -qF "'$1'" "$err"; then
    echo "ok   $* -> refused: $(cat "$err")"
  else
    echo "FAIL $* -> exit $status, stdout '${out}', stderr '$(cat "$err")', expected a refusal"
    fail=1
  fi
  rm -f "$err"
}

refused foo
refused 0.3
refused 0.3.0.1
refused 0.3.0-rc1
refused v0.3.0
refused 0.03.0     v0.2.24
refused ''

exit $fail
