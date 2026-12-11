#!/usr/bin/env bash
# Typecheck the agda-unimath-style formalization in unimath/src against the
# pinned agda-unimath commit, then check the upstream-shaped patches:
#   upstream/agda-unimath-sec4.patch  (Shulman §4, also mirrored in src/)
#   upstream/agda-unimath-sec6.patch  (Shulman Thm 6.2 and Thm 7.1; applied on
#                                      top of the §4 patch)
#
#   AGDA_BIN      Agda 2.8.0 executable           (default: agda)
#   AGDA_UNIMATH  agda-unimath checkout to use    (default: fresh clone in $WORK)
#   WORK          scratch directory               (default: mktemp -d)
set -euo pipefail

PIN=6ccc9c784201eb7c07f0cdc4eb646d20c5d36817
AGDA_VERSION=2.8.0
HERE="$(cd "$(dirname "$0")" && pwd)"
AGDA_BIN="${AGDA_BIN:-agda}"
WORK="${WORK:-$(mktemp -d)}"

"$AGDA_BIN" --version | grep -q "Agda version ${AGDA_VERSION}$" \
  || { echo "need Agda ${AGDA_VERSION}"; exit 1; }

if [ -z "${AGDA_UNIMATH:-}" ]; then
  AGDA_UNIMATH="$WORK/agda-unimath"
  git init -q "$AGDA_UNIMATH"
  git -C "$AGDA_UNIMATH" fetch -q --depth 1 \
    https://github.com/UniMath/agda-unimath.git "$PIN"
  git -C "$AGDA_UNIMATH" checkout -q FETCH_HEAD
fi
test "$(git -C "$AGDA_UNIMATH" rev-parse HEAD)" = "$PIN" \
  || { echo "agda-unimath is not at the pinned commit $PIN"; exit 1; }

# 1. Forbidden constructs in our own sources.
if grep -nE 'postulate|TERMINATING|NON_TERMINATING|NO_POSITIVITY_CHECK|NO_UNIVERSE_CHECK|--type-in-type|--allow-unsolved-metas|\{!|!\}|^ *-- *TODO' \
     -r "$HERE/src"; then
  echo "forbidden construct found"; exit 1
fi
# ... and in the lines the upstream patches add.
if grep -hE '^\+' "$HERE"/upstream/*.patch | grep -v '^+++' \
     | grep -nE 'postulate|TERMINATING|NO_POSITIVITY_CHECK|NO_UNIVERSE_CHECK|--type-in-type|--allow-unsolved-metas|\{!|!\}|TODO'; then
  echo "forbidden construct added by an upstream patch"; exit 1
fi

# 2. Typecheck our library against the pinned agda-unimath.
export AGDA_DIR="$WORK/agda-dir"
mkdir -p "$AGDA_DIR"
printf '%s\n%s\n' "$AGDA_UNIMATH/agda-unimath.agda-lib" \
  "$HERE/shulman-unimath.agda-lib" > "$AGDA_DIR/libraries"
(cd "$HERE/src" && "$AGDA_BIN" shulman-section-4.lagda.md)

# 3. Upstream shape: apply the patch to a copy of the pinned agda-unimath and
#    typecheck the literature page and the namespace index modules.
UP="$WORK/upstream"
rm -rf "$UP" && git clone -q "$AGDA_UNIMATH" "$UP"
git -C "$UP" apply "$HERE/upstream/agda-unimath-sec4.patch"
git -C "$UP" apply "$HERE/upstream/agda-unimath-sec6.patch"
# Reuse interface files of the pinned checkout, if any (speeds up step 3).
[ -d "$AGDA_UNIMATH/_build" ] && cp -a "$AGDA_UNIMATH/_build" "$UP/"
for f in set-theory/coproduct-decomposition-cantor-space \
         foundation/incoherent-idempotence-witnesses \
         foundation/idempotent-maps-that-do-not-split; do
  cmp "$HERE/src/$f.lagda.md" "$UP/src/$f.lagda.md" \
    || { echo "patch and src differ: $f"; exit 1; }
done
(cd "$UP/src" && unset AGDA_DIR && \
  "$AGDA_BIN" foundation/sequential-limits.lagda.md && \
  "$AGDA_BIN" foundation/split-idempotent-maps.lagda.md && \
  "$AGDA_BIN" foundation/splittings-of-quasicoherently-idempotent-maps.lagda.md && \
  "$AGDA_BIN" literature/idempotents-in-intensional-type-theory.lagda.md && \
  "$AGDA_BIN" set-theory.lagda.md && "$AGDA_BIN" foundation.lagda.md)

echo "OK: unimath/ typechecks against agda-unimath $PIN with Agda $AGDA_VERSION"
