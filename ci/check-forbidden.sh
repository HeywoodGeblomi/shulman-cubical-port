#!/bin/bash
# Fail if any .agda file under the given directories (default: src/Port) contains
# `postulate`, a TERMINATING pragma, or a hole `{!` outside comments.
# Comments are `-- ...` line comments and nested `{- ... -}` blocks; `{-# ... #-}`
# pragmas are NOT comments (so `{-# TERMINATING #-}` is caught).
cd "$(dirname "$0")/.."
exec python3 ci/check_forbidden.py "${@:-src/Port}"
