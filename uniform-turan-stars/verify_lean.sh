#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"

echo "1/4  Building with warnings treated as failures"
lake --wfail build

echo "2/4  Replaying the project declarations in the Lean kernel"
# A module prefix selects the root and every local submodule. Check coverage
# explicitly so a missing build artifact cannot silently shrink the audit.
replay=$(lake env leanchecker --verbose UniformStars)
printf '%s\n' "$replay"
for source in UniformStars.lean UniformStars/*.lean; do
  module=${source%.lean}
  module=${module//\//.}
  if ! grep -Fxq "replaying $module" <<< "$replay"; then
    echo "Missing kernel replay for $module" >&2
    exit 1
  fi
done

echo "3/4  Checking the transitive axiom dependencies of the public results"
results=(
  theorem_1_weighted_palette_upper
  theorem_1_uniform_palette_upper
  theorem_1_lower_construction
  theorem_1_uniform_turan
  theorem_3_palette_equality
  four_leaves_quantitative_stability
  even_r_bipartite_extremal
  uniformDensity_mem_badPaletteDensities
  badPaletteDensities_sSup
  palette_equality_iff
  four_leaves_finite_cert
)
report=$(
  {
    printf '%s\n' 'import UniformStars' 'set_option format.width 1000'
    printf '#print axioms UniformStars.%s\n' "${results[@]}"
  } | lake env lean --stdin
)
printf '%s\n' "$report"
# Require a complete, single-line report for each declaration. Match the
# entire list, including closing bracket, so extra dependencies fail.
allowed='(propext|Classical\.choice|Quot\.sound)'
pattern="^\\[$allowed(, $allowed)*\\]$"
for name in "${results[@]}"; do
  prefix="'UniformStars.$name' depends on axioms: "
  line=$(grep -F "'UniformStars.$name' " <<< "$report") || {
    echo "Missing dependency report for $name" >&2
    exit 1
  }
  if [[ "$line" == "'UniformStars.$name' does not depend on any axioms" ]]; then
    continue
  fi
  if [[ "$line" != "$prefix"* || ! ${line#"$prefix"} =~ $pattern ]]; then
    echo "Unexpected dependencies or malformed report for $name" >&2
    exit 1
  fi
done

echo "4/4  Scanning all project Lean sources"
if grep -rEn --include='*.lean' 'sorry|admit|axiom|native_decide|unsafe' UniformStars UniformStars.lean; then
  echo "Forbidden source text found" >&2
  exit 1
else
  status=$?
  if [[ $status -ne 1 ]]; then
    echo "Source scan failed" >&2
    exit "$status"
  fi
fi
echo "Verified all project modules and ${#results[@]} dependency reports."
