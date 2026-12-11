#!/bin/bash
# Typecheck every clean module (via src/Everything.agda). Exits nonzero on failure.
# Build output: ./_build -> /var/tmp/shulman-cubical-port-build/project-_build
# Library registry: AGDA_DIR=/var/tmp/shulman-cubical-port-build/agda-dir (own copy of cubical-0.9).
set -o pipefail
cd "$(dirname "$0")"
B=/var/tmp/shulman-cubical-port-build
export AGDA_DIR=$B/agda-dir
mkdir -p logs
"$B/tools/agda" src/Everything.agda 2>&1 | tee logs/build_all.log
rc=${PIPESTATUS[0]}
echo "build_all.sh: agda exit $rc"
exit $rc
