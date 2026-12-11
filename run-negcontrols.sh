#!/bin/bash
# Each file under src/NegControls must FAIL to typecheck. Exits nonzero if any is accepted.
cd "$(dirname "$0")"
# Overridable (CI sets these); the defaults are the original local layout.
B=${SHULMAN_BUILD:-/var/tmp/shulman-cubical-port-build}
AGDA_BIN=${AGDA_BIN:-$B/tools/agda}
export AGDA_DIR=${AGDA_DIR:-$B/agda-dir}
mkdir -p logs
pass=0; fail=0
for f in src/NegControls/*.agda; do
  log="logs/neg-$(basename "$f" .agda).log"
  if "$AGDA_BIN" "$f" > "$log" 2>&1; then
    echo "[FAIL] $f typechecked but should not"; fail=$((fail+1))
  else
    err=$(grep -m1 -oE "error: \[[A-Za-z.]+\]" "$log")
    [ -z "$err" ] && err=$(grep -m1 -iE "unsolved|error" "$log")
    echo "[PASS] $f rejected: $err"; pass=$((pass+1))
  fi
done
echo "NEG SUMMARY: $pass rejected as expected, $fail unexpectedly accepted"
[ "$fail" -eq 0 ]
