#!/bin/bash
# Typecheck every clean module (via src/Everything.agda). Exits nonzero on failure.
# AGDA_BIN: Agda executable (default: agda on PATH).
# AGDA_DIR: library registry directory (default: unset, so Agda uses ~/.agda).
# AGDA_LIBRARIES: libraries file (default: ~/.agda/libraries). When this is not
# the default and AGDA_DIR is unset, AGDA_DIR is that file's directory.
# The file must be named "libraries".
set -o pipefail
cd "$(dirname "$0")"

AGDA_BIN=${AGDA_BIN:-agda}
AGDA_LIBRARIES=${AGDA_LIBRARIES:-"$HOME/.agda/libraries"}
if [ -z "${AGDA_DIR:-}" ]; then
  unset AGDA_DIR
  if [ "$AGDA_LIBRARIES" != "$HOME/.agda/libraries" ]; then
    if [ "$(basename -- "$AGDA_LIBRARIES")" != "libraries" ]; then
      echo "build_all.sh: AGDA_LIBRARIES must be a file named 'libraries' (got: $AGDA_LIBRARIES)" >&2
      exit 2
    fi
    export AGDA_DIR="$(dirname -- "$AGDA_LIBRARIES")"
  fi
else
  export AGDA_DIR
fi

mkdir -p logs
"$AGDA_BIN" src/Everything.agda 2>&1 | tee logs/build_all.log
rc=${PIPESTATUS[0]}
echo "build_all.sh: agda exit $rc"
exit $rc
