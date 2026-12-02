#!/bin/sh
# Builds everything.  Usage: scripts/build.sh [--clean]
# Run `lake exe cache get` first to download the Mathlib build cache.
set -e
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
[ "$1" = "--clean" ] && rm -rf .lake/build
mkdir -p build-logs
LEAN_NUM_THREADS="${THREADS:-4}" lake build QuadraticLargeSieve 2>&1 | tee build-logs/build.log | tail -5
