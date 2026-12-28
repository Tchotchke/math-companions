#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"

lean --version
lake --version
echo "1/4  Building with warnings treated as failures"
time lake --wfail build

# Check that every local source is part of the kernel replay.
echo "2/4  Replaying all project declarations in the Lean kernel"
sources=$(find . -name .lake -prune -o -name .git -prune -o -type f -name '*.lean' -print)
replay=$(lake env leanchecker --verbose TuranK5)
printf '%s\n' "$replay"
count=0
while IFS= read -r source; do
  module=${source#./}
  module=${module%.lean}
  module=${module//\//.}
  if ! grep -Fxq "replaying $module" <<< "$replay"; then
    echo "Missing kernel replay for $module" >&2
    exit 1
  fi
  count=$((count+1))
done <<< "$sources"

echo "3/4  Checking statements and transitive axiom dependencies"
results=(
  isK5Free_iff complete_count edgeCount_le le_ex ex_attained
  verified pattern26_spec omission_counts pattern26_k5_free weight_sum weight_pos
  no_diagonal missing_mass total_mass surplus delta_bound cubic26 quadratic26
  blocks_count label26_count blowup26_k5_free blowup26_edgeCount blowup26_strict
  turan_k5_disproof_exact Beats.descend turan_k5_all_n turan_k5_ex_all_n
  turan_k5_disproof_all_large_n turan_k5_rational turan_k5_ex turan_k5_epsilon
  combine_free combine_count pad_graph Family.large repeated_family
  turan_kk_asymptotic_disproof normalized_constant
  cubic_recurrence Six.cache_verified Six.six_verified Six.free Six.mass_formula
  Six.seed_mass Six.seed_free Six.seed_family improved_all turan_all_k_disproof
  cstar_upper cstar_strict
)
report=$(
  {
    printf '%s\n' 'import TuranK5' 'set_option format.width 1000'
    printf '#check TuranK5.%s\n' "${results[@]}"
    printf '#print axioms TuranK5.%s\n' "${results[@]}"
  } | lake env lean --stdin
) || { printf '%s\n' "$report" >&2; exit 1; }
printf '%s\n' "$report"
allowed='(propext|Classical\.choice|Quot\.sound)'
pattern="^\\[$allowed(, $allowed)*\\]$"
for name in "${results[@]}"; do
  prefix="'TuranK5.$name' depends on axioms: "
  line=$(grep -F "'TuranK5.$name' " <<< "$report") || {
    echo "Missing dependency report for $name" >&2
    exit 1
  }
  if [[ "$line" == "'TuranK5.$name' does not depend on any axioms" ]]; then
    continue
  fi
  if [[ "$line" != "$prefix"* || ! ${line#"$prefix"} =~ $pattern ]]; then
    echo "Unexpected dependencies or malformed report for $name" >&2
    exit 1
  fi
done

echo "4/4  Scanning all project Lean sources"
while IFS= read -r source; do
  if grep -nEH 'sorry|admit|axiom|native_decide|unsafe' "$source"; then
    echo "Forbidden source text in $source" >&2
    exit 1
  else
    status=$?
    if [[ $status -ne 1 ]]; then
      echo "Source scan failed for $source" >&2
      exit "$status"
    fi
  fi
done <<< "$sources"
echo "PASS  Verified $count modules and ${#results[@]} dependency reports."
