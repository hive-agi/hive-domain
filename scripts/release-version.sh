#!/usr/bin/env bash
# Print the version a release run publishes.
#
# Usage: scripts/release-version.sh VERSION [TAG...]
#   VERSION  the contents of ./VERSION, a floor
#   TAG...   the repository's release tags, e.g. $(git tag -l 'v[0-9]*')
#
# VERSION must be MAJOR.MINOR.PATCH of decimal numbers without leading zeros
# (0.3.0, 1.12.4); anything else (foo, 0.3, 0.3.0-rc1, v0.3.0, 0.03.0) is
# refused: exit 1, nothing on stdout, one stderr line naming the value. A
# published version cannot be taken back, so a value this script cannot read is
# never released.
#
# Only tags of the form vMAJOR.MINOR.PATCH are read. Any other tag (vfoo,
# v0.3.0-rc1, v0.4, v0.2.08) is ignored, as if it did not exist.
#
# Base = max(VERSION, newest v* tag). When the base has no v<base> tag yet,
# VERSION was raised by hand (a minor or major bump): release it as written.
# Otherwise release the next patch of the base.
set -euo pipefail

SEMVER='(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)'

FLOOR=$(printf '%s' "${1?usage: release-version.sh VERSION [TAG...]}" | tr -d '[:space:]')
shift

if ! printf '%s\n' "$FLOOR" | grep -qxE "$SEMVER"; then
  echo "release-version.sh: VERSION '$FLOOR' is not MAJOR.MINOR.PATCH; refusing to release it" >&2
  exit 1
fi

LAST=$(printf '%s\n' "$@" | grep -xE "v$SEMVER" | sed 's/^v//' | sort -V | tail -n1 || true)
BASE=$(printf '%s\n%s\n' "$FLOOR" "${LAST:-$FLOOR}" | sort -V | tail -n1)

if printf '%s\n' "$@" | grep -qxF "v${BASE}"; then
  IFS=. read -r MAJOR MINOR PATCH <<<"$BASE"
  NEXT="${MAJOR}.${MINOR}.$((PATCH + 1))"
  echo "VERSION floor $FLOOR, newest tag ${LAST:-none}: v$BASE is tagged, releasing the next patch $NEXT" >&2
  printf '%s\n' "$NEXT"
else
  echo "VERSION floor $FLOOR, newest tag ${LAST:-none}: $BASE has no tag yet, releasing it as written" >&2
  printf '%s\n' "$BASE"
fi
