#!/bin/bash
# Each file under src/NegControls must FAIL to typecheck. Exits nonzero if any is accepted.
cd "$(dirname "$0")"
B=/var/tmp/shulman-cubical-port-build
export AGDA_DIR=$B/agda-dir
mkdir -p logs
pass=0; fail=0
for f in src/NegControls/*.agda; do
  log="logs/neg-$(basename "$f" .agda).log"
  if "$B/tools/agda" "$f" > "$log" 2>&1; then
    echo "[FAIL] $f typechecked but should not"; fail=$((fail+1))
  else
    err=$(grep -m1 -oE "error: \[[A-Za-z.]+\]" "$log")
    [ -z "$err" ] && err=$(grep -m1 -iE "unsolved|error" "$log")
    echo "[PASS] $f rejected: $err"; pass=$((pass+1))
  fi
done
echo "NEG SUMMARY: $pass rejected as expected, $fail unexpectedly accepted"
[ "$fail" -eq 0 ]
