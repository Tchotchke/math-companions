"""Check the 81-edge obstruction, its deletion orders and the density gap."""
from fractions import Fraction
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE))  # Also locate the sibling module under python -I.
from verify_0A import EDGES, QS, V, certificates, coloring_ok, constraints, orders

# Table 1 notation, A = 10 through H = 17.
DELETIONS = """
139 169 189 18G 19B 1GH 28A 29F 29G 2AF 2BC 2DH 2EH
35C 469 4CH 567 569 56E 58G 59F 6AH 7AF 8CF 8CH BDG
"""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_deletion(edges, deleted, order):
    """Longest incoming walks on ordered pairs, followed by a direct word check."""
    require(tuple(sorted(order)) == V, f"Invalid permutation for {deleted}")
    pos = {v: i for i, v in enumerate(order)}
    triples = [sorted(e, key=pos.get) for e in edges if e != deleted]
    colors = {pair: 0 for pair in combinations(order, 2)}
    # Every arc ij -> ik strictly increases the position of its second vertex.
    for i, j, k in sorted(triples, key=lambda e: pos[e[2]]):
        colors[i, k] = max(colors[i, k], 1 + colors[i, j])
    for i, j, k in triples:
        require(0 <= colors[i, j] < colors[i, k] <= 2 and colors[j, k] == 0,
                f"Invalid P2 word on {(i, j, k)} after deleting {deleted}")


def check_density_gap():
    """Enclose the cubic maximum and compare it to (35 + 13 sqrt(13))/486."""
    c = 1 - Fraction(79, 80) / 4
    require(c == Fraction(241, 320), "Wrong coefficient for 80 edges")
    d = 1 - c + c*c
    scale = 10**20
    root = isqrt(d.numerator * scale**2 // d.denominator)
    lo, hi = Fraction(root, scale), Fraction(root + 1, scale)
    require(lo**2 <= d < hi**2, "Invalid square root bounds")

    # Enclose the smaller derivative root, then bound the three factors separately.
    left, right = 1 / (1 + c + hi), 1 / (1 + c + lo)
    require(0 < left <= right < Fraction(1, 2), "Invalid maximizer interval")
    lower = left * (1 - right) * (1 - c*right)
    upper = right * (1 - left) * (1 - c*left)
    cutoff = Fraction("0.168184667")
    require(Fraction(5, 32) < Fraction("0.168184666547") < lower <= upper
            < Fraction("0.168184666548") < cutoff, "Cubic maximum outside interval")
    # Clear the positive denominator and square only after checking the sign.
    delta = 486*cutoff - 35
    require(delta > 0 and delta**2 < 13**3, "Cutoff does not separate the densities")
    print("PASS: 0.168184666547 < cubic maximum < 0.168184666548 < 0.168184667 < pi_u(F17).")


def main():
    dropped = {tuple(int(c, 18) for c in word) for word in DELETIONS.split()}
    require(len(EDGES) == len(set(EDGES)) == 107, "Invalid parent graph")
    require(len(DELETIONS.split()) == len(dropped) == 26 and dropped <= set(EDGES),
            "Expected 26 distinct deletions from F17")
    edges = [e for e in EDGES if e not in dropped]
    rows = (HERE / "F17-81-edges.txt").read_text(encoding="ascii").splitlines()
    require([tuple(map(int, row.split())) for row in rows] == edges,
            "Edge list differs from F17 minus the stated triples")
    require(set().union(*edges) == set(V), "Isolated vertex in F^-")
    upper = certificates()
    require(len(upper) == len(QS) == 4, "Missing upper coloring")
    for palette, (order, colors) in zip(QS, upper):
        require(coloring_ok(edges, order, palette, colors), "Invalid upper coloring")
    print("F^-: 26 deletions verified, 81 edges, all four upper colorings valid.")

    # The transitivity clauses come first. Each pattern of length j adds
    # one clause with j-1 literals.
    clauses = list(constraints(V, edges))
    patterns = clauses[2 * comb(len(V), 3):]
    require((sum(len(c) == 3 for c in patterns), sum(len(c) == 4 for c in patterns))
            == (704, 1018), "Unexpected pattern counts")
    outcome, nodes, count = orders(V, edges)
    require(outcome is None and count == len(clauses) == 3082, "Order proof failed")
    print(f"No P2 order on F^- ({count} clauses, {nodes} search nodes).")

    remaining = set(edges)
    for row in (HERE / "deletions81.txt").read_text(encoding="ascii").splitlines():
        edge, order = row.split("|")
        deleted = tuple(map(int, edge.split()))
        require(deleted in remaining, f"Unknown or repeated deletion {deleted}")
        check_deletion(edges, deleted, tuple(map(int, order.split())))
        remaining.remove(deleted)
    require(not remaining, f"Missing witnesses for {sorted(remaining)}")
    print("PASS: all 81 single-edge deletions admit the supplied P2 orders.")
    check_density_gap()


if __name__ == "__main__":
    main()
