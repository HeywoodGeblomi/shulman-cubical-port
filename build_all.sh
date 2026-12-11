#!/bin/bash
# Typecheck every clean module (via src/Everything.agda). Exits nonzero on failure.
# Build output: ./_build -> /var/tmp/shulman-cubical-port-build/project-_build
# Library registry: AGDA_DIR (default /var/tmp/shulman-cubical-port-build/agda-dir); Agda binary: AGDA_BIN.
set -o pipefail
cd "$(dirname "$0")"
# Overridable (CI sets these); the defaults are the original local layout.
B=${SHULMAN_BUILD:-/var/tmp/shulman-cubical-port-build}
AGDA_BIN=${AGDA_BIN:-$B/tools/agda}
export AGDA_DIR=${AGDA_DIR:-$B/agda-dir}
mkdir -p logs
"$AGDA_BIN" src/Everything.agda 2>&1 | tee logs/build_all.log
rc=${PIPESTATUS[0]}
echo "build_all.sh: agda exit $rc"
exit $rc
