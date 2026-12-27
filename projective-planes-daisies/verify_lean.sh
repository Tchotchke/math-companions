#!/bin/sh
set -eu
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"

echo "1/4  Building all Daisies modules with warnings treated as errors"
lake build -K weak.warningAsError=true

echo "2/4  Replaying all project modules in the Lean kernel (leanchecker)"
for mod in Daisies.Defs Daisies.Constructions Daisies.Stability Daisies.Intermediate Daisies.Separation Daisies.EqualityStability Daisies.Main Daisies; do
  echo "replaying $mod"
  lake env leanchecker "$mod"
done

echo "3/4  Checking transitive axiom dependencies of all top-level results"
AXIOM_OUT=$(lake env lean --stdin <<'EOF'
import Daisies
#print axioms Daisies.theorem_A
#print axioms Daisies.theorem_B
#print axioms Daisies.theorem_C
#print axioms Daisies.corollary_1
#print axioms Daisies.corollary_1_iff
#print axioms Daisies.corollary_2
#print axioms Daisies.corollary_3
#print axioms Daisies.theorem_D
#print axioms Daisies.bruck_ryser
#print axioms Daisies.no_plane_six
#print axioms Daisies.no_plane_33
#print axioms Daisies.lemma_2_quantitative_stability
#print axioms Daisies.lemma_3_two_graph_pairing
EOF
)
printf '%s\n' "$AXIOM_OUT"
python3 - "$AXIOM_OUT" <<'PY'
import re, sys
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = [l.strip() for l in sys.argv[1].splitlines() if l.strip()]
assert len(lines) == 13, f"Expected 13 axiom reports, got {len(lines)}"
for line in lines:
    if "does not depend on any axioms" in line:
        continue
    m = re.match(r"^'[^']+' depends on axioms: \[([^\]]*)\]$", line)
    assert m, f"Unexpected line: {line}"
    used = {a.strip() for a in m.group(1).split(",") if a.strip()}
    extra = used - allowed
    assert not extra, f"Disallowed axioms {extra} in: {line}"
print("All 13 top-level theorems depend exclusively on standard Lean axioms.")
PY

echo "4/4  Scanning all Lean sources for forbidden tokens"
if grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe)\b' Daisies.lean Daisies/; then
  echo "ERROR: Forbidden token found in Lean sources!" >&2
  exit 1
fi
echo "PASS  All Lean 4 checks, kernel replays, and axiom audits succeeded."
