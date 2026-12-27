#!/usr/bin/env bash
# Puts the bun the JavaScript gate is measured with into the directory $1. A
# direct download, checked against the digest of the release, for the reason
# scripts/install-deno.sh gives. The baseline build runs on every x86-64 runner,
# also on one without AVX2.
set -euo pipefail
version=1.4.5
digest=dcb23a18a1c2fff12d57bcef696dbbb42eb67fde29f43816ecb595459a24c463
bin="${1:?usage: scripts/install-bun.sh <directory>}"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
curl -fsSL -o "$work/bun.zip" \
  "https://github.com/oven-sh/bun/releases/download/bun-v$version/bun-linux-x64-baseline.zip"
echo "$digest  $work/bun.zip" | sha256sum -c -
command -v unzip >/dev/null 2>&1 || { sudo apt-get update && sudo apt-get install -y unzip; }
mkdir -p "$bin"
unzip -o -q -j "$work/bun.zip" '*/bun' -d "$bin"
"$bin/bun" --version
