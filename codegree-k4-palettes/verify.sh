#!/bin/sh
# Rebuild each finite certificate from sources next to this script.
set -eu
case "$#:${1-}" in
    0:) fast=no ;;
    1:--fast) fast=yes ;;
    *) printf 'Usage: %s [--fast]\n' "$0" >&2; exit 2 ;;
esac
CDPATH=''
export CDPATH
cd -P "$(dirname "$0")"
build=$(mktemp -d "$PWD/.verify.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
trap 'exit 1' HUP INT TERM
export TMPDIR="$build"
cd cert

check_python() {
    python3 -IB "$1.py"
}

compile_check() {
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -ftrapv "$1.cpp" -o "$build/$1"
}

printf '%s\n' 'Mixed relations and two-part bounds'
check_python verify_core
check_python two_checks
compile_check c3_three
"$build/c3_three"
if [ "$fast" = no ]; then
    compile_check c4_simplex
    "$build/c4_simplex"
else
    printf '%s\n' 'SKIPPED four-color simplex replay (--fast)'
fi
compile_check c4_binary
"$build/c4_binary"

printf '%s\n' 'Binary palettes, matchings and block obstructions'
check_python verify_binary
check_python verify_binary_profiles
check_python verify_binary_p4

printf '%s\n' 'Distinct indices, internal tests, flat codegrees and obstructions'
for unit in verify_reduced weighted5 ternary4 internal; do
    compile_check "$unit"
    "$build/$unit"
done
"$build/internal" binary
"$build/internal" binary rows
for unit in verify_variants verify_flat verify_apex verify_dual; do
    check_python "$unit"
done
if [ "$fast" = yes ]; then
    printf '%s\n' 'Fast verification passed (four-color simplex omitted).'
else
    printf '%s\n' 'All exact certificates passed.'
fi
