#!/bin/sh
set -eu
unset CDPATH
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/covering-exact.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
"${CXX:-c++}" -std=c++17 -O2 -ftrapv seven.cpp -o "$tmp/seven"
"$tmp/seven"
python3 -I -S -B verify.py "$@"
echo 'PASS  All exact certificates'
