#!/bin/bash
# N6 must FAIL to typecheck. Exits nonzero if it is accepted.
cd "$(dirname "$0")"
# Overridable (CI sets these); the defaults are the original local layout.
B=${SHULMAN_BUILD:-/var/tmp/shulman-cubical-port-build}
AGDA_BIN=${AGDA_BIN:-$B/tools/agda}
export AGDA_DIR=${AGDA_DIR:-$B/agda-dir}
mkdir -p logs
f=src/NegControls/N6ConstantRetraction.agda
log=logs/neg-N6ConstantRetraction.log
if "$AGDA_BIN" "$f" > "$log" 2>&1; then
  echo "[FAIL] $f typechecked but should not"; exit 1
else
  echo "[PASS] $f rejected: $(grep -m1 -oE 'error: \[[A-Za-z.]+\]' "$log")"; exit 0
fi
