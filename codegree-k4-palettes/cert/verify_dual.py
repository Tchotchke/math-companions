"""Ordinary codegrees, covering scores and cyclic examples."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

if not __debug__:
    raise SystemExit("Assertions must be enabled")

# Missing triples are translates of (0,a,b). The second list gives the
# predicted outgoing differences after comparing scores and breaking ties.
examples = {
    7: ([(1, 3), (1, 5)], {1, 2, 3}),
    9: ([(1, 2), (1, 4), (2, 5), (2, 6)], {2, 3, 5, 8}),
    11: ([(1, 2), (1, 3), (1, 7), (2, 6), (2, 8), (3, 7)], {2, 3, 5, 7, 10}),
}


def check(n, missing):
    vertices = range(n)
    assert missing <= set(combinations(vertices, 3))
    assert all(missing.intersection(combinations(q, 3)) for q in combinations(vertices, 4))
    pairs = list(combinations(vertices, 2))
    link = {x: {tuple(u for u in t if u != x) for t in missing if x in t}
            for x in vertices}
    scores = {}
    for x, y in pairs:
        a = [i for i in vertices if i not in (x, y) and tuple(sorted((x, y, i))) not in missing]
        inside = set(combinations(a, 2))
        fx, fy = link[x] & inside, link[y] & inside
        assert fx | fy == inside
        c = len(inside)
        assert len(fx) + len(fy) - c == len(fx & fy)
        for u, v, e in ((x, y, len(fx)), (y, x, len(fy))):
            scores[u, v] = len(a), e
            if 2*e >= c and a:
                assert Q(2*e, len(a)**2) >= Q(1, 2) - Q(1, 2*len(a))
    return min(a for a, e in scores.values()), scores, link


def cycles():
    attained = {}
    for n, (seeds, outgoing) in examples.items():
        missing = {tuple(sorted((i, (i+a) % n, (i+b) % n)))
                   for a, b in seeds for i in range(n)}
        minimum, scores, link = check(n, missing)
        attained[n] = minimum
        assert minimum == len(outgoing) == n//2
        forced = set()
        for (x, y), (a, e) in scores.items():
            c = comb(a, 2)
            other = scores[y, x][1]
            diff = (y-x) % n
            win = e > other or (e == other and 2*diff < n)
            assert win == (diff in outgoing)
            if win:
                assert 2*e >= c
            if 2*other < c:
                forced.add((x, y))
                assert win and (e, other, c) == (9, 7, 15)
        assert forced == ({(x, (x+3) % n) for x in range(n)} if n == 11 else set())
        if n == 9:
            a, e = scores[0, 1]
            p = Q(len(link[0]), comb(n-1, 2))
            assert (a, e, p) == (4, 3, Q(3, 7))
            assert Q(2*e, a*a)-p == -Q(3, 56)
        print("Cyclic", n, "minimum", minimum, "outgoing", sorted(outgoing), "forced", len(forced))
        for m in range(5 if n == 7 else n-1, n):
            attained[m] = check(m, {t for t in missing if max(t) < m})[0]
    attained[4] = check(4, {(0, 1, 2)})[0]
    return tuple(attained[n] for n in range(4, 12))


def ordinary_bounds():
    # A pair-disjoint family of three triples cannot fit on five vertices.
    assert 2*2 < comb(5, 4) and 3*3-3 > 5
    # The 36-edge bound on eight vertices is certified in verify_reduced.cpp.
    m8 = comb(8, 3)-36
    assert 3*m8 > 2*comb(8, 2)
    m9 = (9*m8+5)//6
    m10 = (10*m9+6)//7
    assert (m8, m9, m10) == (20, 30, 43)
    # Consequences of maximum missing pair degree at most three on ten vertices.
    cap = 9*3//2
    assert 10*cap-3*m10 == 1
    high_pairs = m8-m10+2*cap
    assert high_pairs == 3
    low_pair = 2*cap-8*high_pairs
    assert low_pair == 2 and 9*low_pair < 2*(cap-1)
    # Lower bounds on the maximum missing pair degree persist upon adding vertices.
    return tuple(n-2-d for n, d in enumerate((1, 2, 2, 2, 3, 3, 4, 4), 4))


def forced_cycle():
    bits = '1101100010101010011100101000'
    colors = dict(zip(combinations(range(8), 2), bits))
    missing = {(i, j, k) for i, j, k in combinations(range(8), 3)
               if colors[i, j] == colors[i, k]}
    _, scores, _ = check(8, missing)
    for x, y in ((4, 5), (5, 7), (7, 4)):
        a, e = scores[x, y]
        assert 2*e > comb(a, 2) > 2*scores[y, x][1]


values = cycles()
assert values == ordinary_bounds() == (1, 1, 2, 3, 3, 4, 4, 5)
forced_cycle()
print("Ordinary codegree maxima for orders 4 through 11", values)
print("Centered cut -3/56 and forced cycle on eight vertices verified")


def match(U, B, UU, UB, BB, ZZ, scale):
    """Match the six moments with a bounded rational law on (u,b,z)."""
    # A two-point law for b, then linear regression of u on b with
    # independent three-point residual. The signed imbalance is symmetric.
    b1 = BB / B
    p = B / b1
    slope = (UB - U*B) / (BB - B*B)
    variance = UU - U*U - slope**2 * (BB - B*B)
    width = Q(1, 200)
    r = variance / width**2
    s = ZZ / (BB * scale**2)
    assert all(0 < t < 1 for t in (p, r, s))

    def signed(step, prob):
        return [(0, 1-prob), (step, prob/2), (-step, prob/2)]

    forced = 0
    totals = [0]*10
    for (b, pb), (noise, pn), (sign, ps) in product(
            [(0, 1-p), (b1, p)], signed(width, r), signed(scale, s)):
        u = U + slope * (b-B) + noise
        z = sign*b
        # b, (u-b+z)/2 and (u-b-z)/2 are the three covered outcomes.
        assert Q(513, 1000)**2 < u <= 1 and 0 <= b <= u - abs(z)
        if b < abs(z):
            forced += pb*pn*ps
        vals = (1, u, b, z, u*u, u*b, b*b, z*z, u*z, b*z)
        totals = [v + pb*pn*ps*w for v, w in zip(totals, vals)]
    assert forced == (0 if scale < 1 else p*s)
    assert totals == [1, U, B, 0, UU, UB, BB, ZZ, 0, 0]


# Rational targets of the six-moment projection, in the order
# E u, E b, E u^2, E ub, E b^2, E z^2. They specify a standalone test.
targets = (
    Q(7787726024449140781235272307, 27853650883921068530624081115),
    Q(290064194859656723094168211, 5570730176784213706124816223),
    Q(241938440477497553156627728, 3094850098213452058958231235),
    Q(135147793203913917645603074, 9284550294640356176874693705),
    Q(6164130599608303303476016, 1856910058928071235374938741),
    Q(30154388651286023305997156, 9284550294640356176874693705),
)
assert [int(q*10**9) for q in targets] == [
    279594443, 52069331, 78174526, 14556202, 3319563, 3247802]
for scale in (Q(99, 100), Q(3, 2)):
    match(*targets, scale)

# Symmetric fractional complement on seven equal classes.
def complement(i, j, k):
    key = tuple(sorted((i, j, k)))
    if i == k == j:
        return Q(1, 4)
    if len(set(key)) == 2:
        return Q(1, 2)
    return int(key in missing7)


missing7 = {tuple(sorted((i, (i+a)%7, (i+b)%7)))
            for a,b in examples[7][0] for i in range(7)}
for row in product(range(7),repeat=4):
    assert sum(complement(*t) for t in combinations(row,3)) >= 1
for i,j in product(range(7),repeat=2):
    values = [complement(i,j,k) for k in range(7)]
    assert sum(values)/7 == Q(12+(i==j),28)
    assert values.count(0) == (0 if i==j else 3)
print("PASS rational moment laws and seven-class fractional complement")
