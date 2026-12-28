#!/usr/bin/env bash
# Offline after installing the pinned toolchain and building the mathlib imports.
set -euo pipefail
unset CDPATH
cd -- "$(dirname -- "$0")"
export LC_ALL=C
if ! command -v lean >/dev/null && [[ -d ${HOME:-}/.elan/bin ]]; then
    export PATH="$HOME/.elan/bin:$PATH"
fi
version=$(lean --version)
printf '%s\n' "$version"
[[ $version == 'Lean (version 4.37.1,'* ]] || {
    echo 'Expected Lean 4.37.1. See README.md.' >&2
    exit 1
}
command -v leanchecker >/dev/null || { echo 'Missing leanchecker.' >&2; exit 1; }
packages=${MATHLIB_PACKAGES:-.lake/packages}
if [[ ! -d "$packages/mathlib/.lake/build/lib/lean" ]]; then
    echo 'Install the mathlib cache or set MATHLIB_PACKAGES as described in README.md.' >&2
    exit 1
fi

out=$(mktemp -d "${TMPDIR:-/tmp}/covering-lean.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
# Exclude existing project artifacts and any inherited search path.
export LEAN_PATH="$out"
for dir in "$packages"/*/.lake/build/lib/lean; do
    if [[ -d "$dir" ]]; then LEAN_PATH="$LEAN_PATH:$dir"; fi
done

# Require a complete report for each named theorem and lemma, including
# private helpers. Match the entire report so extra dependencies fail.
check_module() {
    local module=$1 ns=$2 name report="$out/$1.axioms"
    shift 2
    echo "Checking $module.lean"
    if grep -nE 'sorry|admit|native_decide|unsafe|(^|[^[:alnum:]_])axiom([^[:alnum:]_]|$)' "$module.lean"; then
        echo "Forbidden declaration or proof shortcut in $module.lean" >&2
        exit 1
    else
        [[ $? == 1 ]] || exit 1
    fi
    [[ $(grep -Ec '^(private )?(lemma|theorem) ' "$module.lean") == "$#" ]] || {
        echo "Unexpected lemma count in $module.lean" >&2
        exit 1
    }
    lean -DwarningAsError=true -o "$out/$module.olean" "$module.lean" | tee "$report"
    for name in "$@"; do
        case "$name" in
            _private.*) name="$name" ;;
            *) name="$ns.$name" ;;
        esac
        case "$name" in
            PairRule.both|PairRule.six)
                echo "'$name' does not depend on any axioms" ;;
            *)
                echo "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" ;;
        esac
    done > "$out/expected"
    diff -u "$out/expected" "$report"
    leanchecker --verbose "$module" | tee "$out/replay"
    grep -Fxq "replaying $module" "$out/replay" || {
        echo "Missing kernel replay for $module" >&2
        exit 1
    }
    echo "PASS  $module.lean  ($# axiom reports, kernel replay)"
}

private=_private.Sharp.0.Giraud
check_module Sharp Giraud "$private.triangle" degree_range link_bound \
    "$private.corner" "$private.swap" "$private.sm" "$private.sb" coupling \
    stability_identity unified_bound sharp "$private.variance" "$private.cs" \
    discrepancy_of_fourth finite_bound
check_module Slots Slots Tree.account capacity terminal split four five six
check_module TrackC TrackC Group.local_count Group.combine Group.capacity circle score8 score7
check_module Pair PairRule both six join eight score7
echo 'PASS  Lean 4.37.1  (4 modules, 33 axiom reports)'
