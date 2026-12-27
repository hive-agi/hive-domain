#!/usr/bin/env bash
# Puts the elm the Elm gate is measured with into the directory $1. A direct
# download, checked against the digest of the release.
set -euo pipefail
version=0.19.3
digest=d11702b31577ed8b720b9d81c52c8a19a52b72b1fcfadef0fcad92f21798c58a
bin="${1:?usage: scripts/install-elm.sh <directory>}"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
curl -fsSL -o "$work/elm.gz" \
  "https://github.com/elm/compiler/releases/download/$version/elm-$version-linux-x64.gz"
echo "$digest  $work/elm.gz" | sha256sum -c -
mkdir -p "$bin"
gunzip -c "$work/elm.gz" > "$work/elm"
install -m 755 "$work/elm" "$bin/elm"
"$bin/elm" --version
