#!/bin/bash
# Each file under src/NegControls must FAIL to typecheck. Exits nonzero if any is accepted.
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
      echo "run-negcontrols.sh: AGDA_LIBRARIES must be a file named 'libraries' (got: $AGDA_LIBRARIES)" >&2
      exit 2
    fi
    export AGDA_DIR="$(dirname -- "$AGDA_LIBRARIES")"
  fi
else
  export AGDA_DIR
fi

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
