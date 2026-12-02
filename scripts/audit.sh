#!/bin/sh
# Scans the sources for `sorry` / `axiom` / `native_decide` and prints the axioms and the
# statements of the headline theorems.  Run scripts/build.sh first.
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
echo "== forbidden tokens (expect no lines) =="
grep -nE "\bsorry\b|^\s*axiom\b|native_decide|\badmit\b" QuadraticLargeSieve.lean QuadraticLargeSieve/*.lean
echo "== #print axioms =="
lake env lean Audit/Headline.lean 2>&1 | grep -v "module system" | tee Audit/headline.out
