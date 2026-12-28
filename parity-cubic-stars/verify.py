"""Single entry point for the integer and rational certificates in main.tex."""
import ast
import sys
from pathlib import Path

if sys.version_info < (3, 9) or not __debug__:
    raise SystemExit("Python 3.9 or later with assertions enabled is required")

root = Path(__file__).resolve().parent
expected = [
    "boxes.py",
    "census.py",
    "extensions.py",
    "general.py",
    "hall.py",
    "mean.py",
    "odd.py",
    "palette.py",
    "quartic.py",
    "small.py",
    "verify.py",
]
files = sorted(root.glob("*.py"))
assert [p.name for p in files] == expected, f"unexpected top-level scripts: {[p.name for p in files]}"
for path in files:
    for node in ast.walk(ast.parse(path.read_bytes(), filename=str(path))):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise SystemExit(f"{path.name}:{node.lineno}: inexact numeric literal")
print(f"PASS  No floating-point literals in {len(files)} Python files")

sys.path.insert(0, str(root))
import palette, general, odd, quartic, mean, boxes, hall, small, census, extensions

extensions.verify()
palette.audit()
palette.comparison()
general.expansions()
general.direct_counts()
for k in range(3, 7):
    general.graph_checks(k)
general.constants()
general.assignment_checks()
general.five_certificate()
general.weights_and_derivatives()
print("PASS  Palette reduction, Theorem A and five-position certificates")

odd.main()
print("PASS  Theorem B identities and both orientations of all 5056 tags")

quartic.patterns()
quartic.constants()
quartic.algebra()
quartic.audit54()
hall.verify()
mean.verify(True)
mean.verify()
boxes.verify()
small.shared(3)
small.shared(4)
census.certify()
print("PASS  Theorem C and small cases")
print("PASS  All finite certificates verified with integers and fractions")
