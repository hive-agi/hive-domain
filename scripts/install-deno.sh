#!/usr/bin/env bash
# Puts the deno the JavaScript gate is measured with into the directory $1. A
# direct download, checked against the digest of the release, because the setup
# action would authenticate against GitHub with a token of another forge.
set -euo pipefail
version=2.9.9
digest=96d071a7efe3104f3aab665ea4cfd7be8268a9b0e1ecdb4648b0108da91dd909
bin="${1:?usage: scripts/install-deno.sh <directory>}"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
curl -fsSL -o "$work/deno.zip" \
  "https://github.com/denoland/deno/releases/download/v$version/deno-x86_64-unknown-linux-gnu.zip"
echo "$digest  $work/deno.zip" | sha256sum -c -
command -v unzip >/dev/null 2>&1 || { sudo apt-get update && sudo apt-get install -y unzip; }
mkdir -p "$bin"
unzip -o -q "$work/deno.zip" -d "$bin"
"$bin/deno" --version
