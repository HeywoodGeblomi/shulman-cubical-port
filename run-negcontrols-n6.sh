#!/bin/bash
# N6 must FAIL to typecheck. Exits nonzero if it is accepted.
# AGDA_BIN: Agda executable (default: agda on PATH).
# AGDA_DIR: library registry directory (default: unset, so Agda uses ~/.agda).
# AGDA_LIBRARIES: libraries file (default: ~/.agda/libraries). When this is not
# the default and AGDA_DIR is unset, AGDA_DIR is that file's directory.
# The file must be named "libraries".
cd "$(dirname "$0")"

AGDA_BIN=${AGDA_BIN:-agda}
AGDA_LIBRARIES=${AGDA_LIBRARIES:-"$HOME/.agda/libraries"}
if [ -z "${AGDA_DIR:-}" ]; then
  unset AGDA_DIR
  if [ "$AGDA_LIBRARIES" != "$HOME/.agda/libraries" ]; then
    if [ "$(basename -- "$AGDA_LIBRARIES")" != "libraries" ]; then
      echo "run-negcontrols-n6.sh: AGDA_LIBRARIES must be a file named 'libraries' (got: $AGDA_LIBRARIES)" >&2
      exit 2
    fi
    export AGDA_DIR="$(dirname -- "$AGDA_LIBRARIES")"
  fi
else
  export AGDA_DIR
fi

mkdir -p logs
f=src/NegControls/N6ConstantRetraction.agda
log=logs/neg-N6ConstantRetraction.log
if "$AGDA_BIN" "$f" > "$log" 2>&1; then
  echo "[FAIL] $f typechecked but should not"; exit 1
else
  echo "[PASS] $f rejected: $(grep -m1 -oE 'error: \[[A-Za-z.]+\]' "$log")"; exit 0
fi
