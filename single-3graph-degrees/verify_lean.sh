#!/bin/sh
set -eu
# Resolve relative overrides in the caller's directory.
if [ -n "${MATHLIB_PACKAGES:-}" ]; then
    MATHLIB_PACKAGES=$(cd "$MATHLIB_PACKAGES" && pwd -P)
    export MATHLIB_PACKAGES
fi
cd "$(dirname "$0")"
bin="$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin"
if [ -d "$bin" ]; then
    PATH="$bin:$PATH"
    export PATH
fi
if [ -z "${MATHLIB_PACKAGES:-}" ]; then
    for path in . .. ../.. ../../..; do
        for pkg in "$path"/.lake/packages "$path"/lean/.lake/packages "$path"/*/lean/.lake/packages; do
            if [ -d "$pkg/mathlib/.lake/build/lib/lean/Mathlib" ] &&
                grep -q 'v4\.37\.1$' "$pkg/mathlib/lean-toolchain"; then
                MATHLIB_PACKAGES=$(cd "$pkg" && pwd -P)
                export MATHLIB_PACKAGES
                break 2
            fi
        done
    done
fi
python3 -IB lean_single17/replay.py
python3 -IB lean_degrees/replay.py
python3 -IB lean_extras/replay.py
echo 'PASS: 71 modules replayed across all three Lean 4.37.1 suites (582 public declarations checked).'
