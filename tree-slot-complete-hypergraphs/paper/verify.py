#!/usr/bin/env python3
"""Run the exact Python certificates. Use ./verify.sh to include the C++ enumeration."""
import ast
import sys
from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
from runpy import run_path

MODULES = ("affine", "slots", "weighted", "gadgets", "catalogue",
           "giraud", "rotations", "witnesses")


def check_sources(root):
    # Do not descend into virtual environments, caches, or other directories.
    files = {p.name: p for p in root.glob('*.py')}
    expected = {"verify.py"} | {name + ".py" for name in MODULES}
    if set(files) != expected:
        raise SystemExit(f"Python manifest mismatch: missing {sorted(expected - files.keys())}, "
                         f"unexpected {sorted(files.keys() - expected)}")
    for name, path in sorted(files.items()):
        if path.is_symlink() or not path.is_file():
            raise SystemExit(f"Expected regular file: {name}")
        tree = ast.parse(path.read_bytes(), filename=name)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
                raise SystemExit(f"{name}:{node.lineno}: float/complex literal forbidden")
    for name in ("records.txt", "sqs.txt"):
        path = root / name
        if path.is_symlink() or not path.is_file():
            raise SystemExit(f"Missing regular certificate file: {name}")
    print(f"PASS  Python {sys.version.split()[0]}  {len(files)} sources, "
          "assertions on, zero float/complex literals", flush=True)


def ceiling(x, places=12):
    """Decimal ceiling, computed by integer division only."""
    assert isinstance(x, F) and x > 0
    scale = 10**places
    z = -(-x.numerator * scale // x.denominator)
    a, b = divmod(z, scale)
    return f"{a}.{b:0{places}d}"


def stability_identity():
    # At a single corner put u=d, v=e. Averaging recovers u=E d, v=E e
    # and both wedge slacks, without factoring any mixed expectation.
    # On each branch the difference has separate degrees at most
    # (3,2,2,1,1) in (t,d,e,x,y). Interpolate on a full grid per branch.
    half = F(1, 2)
    degrees = (F(0), half, F(1))
    for times in ((F(0), F(1, 3), half, F(2, 3)), (F(2, 3), F(1), F(2), F(3))):
        for t, d, e, x, y in product(times, degrees, degrees, range(2), range(2)):
            s = 1+t
            a = min(3*t, 2)
            b, c, g = 3*s**2-3-a, 3*t-a, t**3-3*t+a
            assert min(a, b, c, g) >= 0 and a <= 2
            assert b == 3*t + 3*t*t + c
            assert g == min(t**3, (t-1)**2*(t+2))
            wa = x + 3*d - 1 - 2*d*d
            wb = y + 3*e - 1 - 2*e*e
            rate = x + 3*s*d + s**3*y + 3*s*s*e
            kernel = (1-2*d)*(1-2*e)
            slack = (wa + (1+b)*wb + 2*(d+e-half)**2 + 2*b*(e-half)**2
                     + 2*a*d*e + c*d + g*y)
            assert slack == rate - 1 - 3*s*s/2 + (1+a*half)*kernel


def endpoint_and_orientation(law):
    # Interpolate the adjoining-vertex rearrangement. Substituting
    # D = 6(1-tau)z^2 removes the radicals in the optimized loss.
    for tau, r, D, z in product((F(0), F(1, 2)), range(2), range(2), map(F, range(1, 6))):
        gap = tau+D + 4*r*z + 6*z**2 + 4*z**3 + z**4 - tau*(1+z)**4
        tail = (1-tau)*(3*z/2 + z**2 + z**3/4)
        assert gap == D + 4*z*(r-tau+tail)
        excess = 6*(1-tau)*z**2
        assert excess/(4*z) + tail == 3*(1-tau)*z + excess/6 + excess*z/24
    # The bit rule gives a quartic and a cubic, including the swap cost.
    for p in (F(i, 8) for i in range(5)):
        q, h = 1-p, F(1, 2)-p
        f, r = law(p)
        assert f == F(5, 16) + 3*h*h/2 + 5*h**4
        assert r == F(5, 16) - 3*h/8 + 3*h*h/4 - 5*h**3/2
        assert law(q)[1]-r == (q-p)*(p*p + q*q - p*q/2)
    for x, k in product(range(2), range(4)):
        if 0 < x+k < 4:
            gap = x+k-1-F(2, 3)*comb(k, 2)
            assert gap >= int(x != (k == 0))
    # Product-one row patterns determine the column-sign probabilities.
    signs = [s for s in product((-1, 1), repeat=3) if prod(s) == 1]
    for p, sigma in product(signs, repeat=2):
        assert 4*int(p == sigma) == 1 + sum(a*b for a, b in zip(p, sigma))


def pair_and_word_checks(witnesses):
    # A surviving coloring has an isolated or universal red vertex at
    # each deletion. Distinct targets identify charges with triangle colors.
    for n, expected in enumerate((2, 8, 44, 200, 0), 2):
        pairs = {e: 1 << i for i, e in enumerate(combinations(range(n), 2))}

        def mask(vertices):
            return sum(pairs[e] for e in combinations(vertices, 2))

        triangles = [mask(t) for t in combinations(range(n), 3)]
        tests = [(mask(q), [mask(t) for t in combinations(q, 3)])
                 for q in combinations(range(n), 4)]
        stars = [sum(bit for e, bit in pairs.items() if i in e) for i in range(n)]
        count = 0
        for red in range(1 << len(pairs)):
            if any((red & q) in (0, q) or all((red & t) not in (0, t) for t in ts)
                   for q, ts in tests):
                continue
            count += 1
            colors = {bool(red & bit) for bit in pairs.values()}
            targets = {bool(red & t) for t in triangles if (red & t) in (0, t)}
            assert n-1 == len(colors) + len(targets)
            remaining = mask(range(n))
            sequence = []
            while remaining:
                incident = (s & remaining for s in stars)
                block = next((b for b in incident if b and (b & red) in (0, b)), None)
                assert block is not None
                sequence.append(bool(block & red))
                remaining ^= block
            assert set(sequence) == colors
            assert {c for c in colors if sequence.count(c) == 2} == targets
        assert count == expected
    # The next nonconstant digit gives different triangle types for a
    # missed 2+1+1 split and a missed 2+2 split under a common initial digit.
    for prefixes, expected in [('000 002 010 020', ['112', '123', '123', '222']),
                               ('000 002 020 021', ['122', '122', '222', '222'])]:
        words = tuple(tuple(map(int, w)) for w in prefixes.split())
        types = [''.join(sorted(str(witnesses['key'](u, v)[1]) for u, v in combinations(t, 2)))
                 for t in combinations(words, 3)]
        assert sorted(types) == expected and not witnesses['word_edge'](words)


def compositions(costs):
    # Regenerate both columns from the verified witnesses. Key by capacity
    # h=k-1. Strictness comes from rounding each exact cost upward.
    assert set(costs) == set(range(6, 26))
    raw = {}
    star = {}
    for k, cost in costs.items():
        h = k-1
        raw[h] = F(ceiling(cost))
        star[h] = F(ceiling(cost*h**3/24, 9))
        assert 0 < raw[h]-cost < F(1, 10**12)
        assert 0 < star[h]-cost*h**3/24 < F(1, 10**9)

    # At masses h/H the rescaled cost is a capacity-weighted average.
    # The consecutive bases 3,4,5 cover all residues for adding 3 to m.
    # Similarly capacities 10,...,19 cover all residues for adding 10.
    scaled = [m**3*raw[3*m] for m in range(3, 6)]
    assert scaled == [F('0.635648104476'), F('0.619740074112'), F('0.604603025750')]
    assert max(scaled) == F('0.635648104476')
    assert max(star[h] for h in range(10, 20)) == F('0.698255613')

    # Minimum total charge over partitions into Table 1 capacities.
    # Keep an attaining partition to recheck the disjoint-cover cost
    # directly, including strictness at the largest rounded average.
    best = {0: (F(0), ())}
    for H in range(5, 65):
        best[H] = min((best[H-h][0] + h*star[h], best[H-h][1] + (h,))
                      for h in star if H-h in best)
    bound = F('0.6650145648')
    assert star[19] == F('0.655121733') < bound < F(2, 3)
    for H in range(46, 65):
        charge, parts = best[H]
        assert sum(parts) == H
        direct = sum(F(h, H)**4*costs[h+1] for h in parts)
        assert direct*H**3/24 < charge/H <= bound
        # Adding 19 preserves the bound, starting in every residue class.
        assert (charge + 19*star[19])/(H+19) < bound
    assert best[50][0] == 50*bound and sorted(best[50][1]) == [14, 17, 19]


def scoreboard(modules, results):
    bounds, rows, simple = results["slots"]
    c4, c5, c6 = bounds
    assert results["affine"] == modules["slots"]["AFFINE_REFERENCE"]
    assert c4 < results["affine"] < F("15.294625115")
    assert c5 < F("164.239615") and c6 < F("1062.475139")
    print("PASS  Theorem A  c_4 < 15.294625115, c_5 < 164.239615, c_6 < 1062.475139")
    print("      Weighted comb limit < 164.239612 by both integrals, depth split 4000 + 3917")
    print("      Finite upper bounds:", ", ".join(map(ceiling, bounds)))
    print(f"PASS  Theorem A  Weighted c_4 optimality certificate (affine binary model), "
          f"30 labelings, {results['weighted']:,} terminal simplices")
    print("      Bounded-mass rank inequality on all 256 affine-root subsets")
    print("      Relaxed maxima for q=2..6:", *results["gadgets"])
    records, checked, unresolved = results["catalogue"]
    print(f"PASS  Catalogue  {records} rows, {checked} block lists, 5 SQS examples, "
          f"{unresolved} open cases conditional on table inputs")

    (f, r), affine_six = results["giraud"]
    stability_identity()
    endpoint_and_orientation(modules["rotations"]["bit_certificate"]())
    print("PASS  Theorem B  Giraud sharpness and unified stability identity on both branches")
    print("      Endpoint loss, orientation and column-sign identities")
    print(f"      Affine-7 Pareto counterexample (f, r) = ({f}, {r})")

    old_seven, elementary, old_eight = results["rotations"]
    values, short, coefficient, reference = results["witnesses"]
    pair_and_word_checks(modules["witnesses"])
    assert set(values) == set(range(6, 13))
    assert values[6] < short < affine_six
    assert values[7] == coefficient / 8 < old_seven
    assert values[8] < old_eight < elementary
    assert reference == [rows[k] for k in range(9, 13)]
    for k in (6, 8, 9, 10, 11, 12):
        assert values[k] < F(ceiling(values[k]))
    assert short < F(ceiling(short))
    print(f"PASS  Theorem C  t(6,4) < {ceiling(values[6])}, "
          f"three orders (5, 11, 23) < {ceiling(short)}")
    print(f"      Two-target cost {simple} < 0.154")
    print(f"PASS  Theorem C  t(7,4) <= {values[7]}, "
          f"t(3m+1,4) <= {coefficient.numerator}/({coefficient.denominator} m^3), m >= 2")
    print("      Permutation-invariant word rule, cost 757/1680, 106,260 five-word shapes")
    print("      Sidorenko Prop. 6.1 seven-set: 0/35 edges as printed, 9/35 reversed")
    print(f"PASS  Theorem C  t(8,4) < {ceiling(values[8])}, elementary bound {elementary}")
    print("      Threshold-graph survivors for n=2..6: 2 8 44 200 0")
    print("PASS  Theorem C  Improved witnesses for k=9..12")
    for k in range(9, 13):
        print(f"      t({k},4) < {ceiling(values[k])}")

    table = modules["slots"]["TABLE"]
    assert set(rows).intersection(table) == {10, 14, 17, 20, 23}
    print("PASS  Theorem C  Finite tree witnesses for k=9..25")
    print("       k  t(k,4) upper   t_* upper      Sidorenko §9, same k")
    for k, cost in sorted(rows.items()):
        star = cost * (k - 1)**3 / 24
        comparison = ""
        if k in table:
            entry = F(table[k], 10**6)
            assert star < entry
            comparison = f"   < {ceiling(entry, 6)}"
        print(f"      {k:2}  {ceiling(cost)}  {ceiling(star, 9)}{comparison}")
    # The improved witnesses replace the tree rows at k=9,...,12.
    compositions({**rows, **values})
    print("PASS  Theorem C  m^3 t(3m+1,4) < 0.635648104476 for m >= 3")
    print("      t_* < 0.698255613 for k >= 11, t_* < 0.6650145648 < 2/3 for k >= 47")
    print("      Capacities 46..64, worst 50 = 14 + 17 + 19, then add 19")


def main():
    if sys.version_info < (3, 9):
        raise SystemExit("Python 3.9 or later required")
    if not __debug__:
        raise SystemExit("Assertions required. Remove -O or -OO.")
    if sys.argv[1:] not in ([], ["--details"]):
        raise SystemExit("Usage: ./verify.sh [--details]")
    root = Path(__file__).resolve().parent
    check_sources(root)

    # Read the checked sources directly, without modifying sys.path or loading
    # sibling bytecode. Each certificate has its own global namespace.
    modules = {name: run_path(str(root / (name + ".py"))) for name in MODULES}
    results = {}
    for name, module in modules.items():
        args = (modules["slots"]["covers"],) if name == "catalogue" else ()
        log = StringIO()
        try:
            with redirect_stdout(log):
                results[name] = module["main"](*args)
        except Exception:
            print(f"FAIL  {name}.py\n{log.getvalue()}", file=sys.stderr)
            raise
        if "--details" in sys.argv:
            print(f"\n{name}.py\n{log.getvalue()}", flush=True)
    scoreboard(modules, results)


if __name__ == "__main__":
    main()
