"""Exact cube, degree, matching and block certificates for Section 4."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations, combinations_with_replacement

if not __debug__:
    raise RuntimeError("Checks require assertions")

BITS = (0, 1)
SIZE = tuple(bin(z).count("1") for z in range(256))
POINTS = tuple(product(BITS, repeat=3))  # ij, ik, jk
MARK = (7, 10)
ZERO = (0, 0)
FULL = (15, 0)
FLAT = (6, 10)
THIN = (7, 0)


def arc(r, x, y):
    return (r >> (2*x + y)) & 1


def rectangle_free(a, b):
    return not any(arc(a, x, y) and arc(a, z, w) and arc(b, x, z) and arc(b, y, w)
                   for x, y, z, w in product(BITS, repeat=4))


def r(e):
    return SIZE[e[0]] - 2


def h(e):
    return r(e) + r(e[::-1])


PAIRS = tuple(e for e in product(range(16), repeat=2) if rectangle_free(*e))
MARKS = tuple(e for e in PAIRS if h(e) > 0)


def conflicts(a, b, opposite):
    # Ordered pairs of points forbidden together at one vertex, including loops.
    s, t = [u for u in range(3) if u != opposite]
    return tuple((1 << i) | (1 << j)
                 for i, x in enumerate(POINTS) for j, y in enumerate(POINTS)
                 if x[opposite] == y[opposite] and
                 arc(a, x[s], y[s]) and arc(b, x[t], y[t]))


# Each bit position is a subset of the eight points.
SUPER = {z: sum(1 << c for c in range(256) if c & z == z)
         for z in range(256) if 1 <= SIZE[z] <= 2}
BY_SIZE = tuple(sum(1 << c for c in range(256) if SIZE[c] == n)
                for n in range(9))


@lru_cache(None)
def forbidden(a, b, opposite):
    bad = 0
    for z in conflicts(a, b, opposite):
        bad |= SUPER[z]
    return bad


def largest(e, x, y):
    bad = (forbidden(e[0], x[0], 2) | forbidden(e[1], y[0], 1) |
           forbidden(x[1], y[1], 0))
    for n in range(8, -1, -1):
        ok = BY_SIZE[n] & ~bad
        if ok:
            return n, (ok & -ok).bit_length() - 1
    raise AssertionError("even the empty cube was rejected")


def losses(e, x, y):
    n, _ = largest(e, x, y)
    return n, 4-n-h(x)-h(y), 4-n-r(x)-r(y)


def local():
    assert len(PAIRS) == 113 and len(MARKS) == 8 and max(map(h, PAIRS)) == 1
    assert all(e[::-1] in PAIRS for e in PAIRS)
    assert all((0, 0, 0, 1, 4)[SIZE[e[0]]] <= 4+h(e) for e in PAIRS if h(e) <= 0)
    assert {e for e in MARKS if r(e)==1} == {(7,10),(7,12),(14,3),(14,5)}
    for a,b in MARKS:
        if SIZE[a] == 3:
            assert all(u & ~a == 0 for u,v in PAIRS if v == b)
            assert all(v & a in (0,2,4) for u,v in PAIRS if u == a)
    assert losses(MARK, FULL, MARK) == (2,1,-1)
    # Test every orientation, including both cyclic ones, with explicit edge slots.
    strips = (3,5,10,12)
    for a,b,c in product(strips, repeat=3):
        for i,j,k in product(BITS, repeat=3):
            e,x,y = [(6,s) if bit else (s,6) for s,bit in ((a,i),(b,j),(c,k))]
            assert all(z in PAIRS for z in (e,x,y))
            assert largest(e,x,y)[0] <= (2 if i == k != j else 4)
    print("PASS rectangle and strip orientations, all 8 tournaments")


def rebate4(t):
    # t points towards the third vertex. Read the mask at that vertex.
    return 0 if h(t) == 1 else (0, 0, 0, 1, 4)[SIZE[t[1]]]


def matching_table():
    # A lower bound on the loss, retaining only the two directed sizes per edge.
    assert len(PAIRS) == 113 and len(MARKS) == 8
    assert all(sorted((r(e), r(e[::-1]))) == [0, 1] for e in MARKS)
    assert all(15 not in e or 0 in e for e in PAIRS)
    assert 2 + Q(1, 3) - Q(7, 8) + Q(4,10**7) < 2
    # 1 + 3y - 9y(1-y) = (1-3y)^2, with equality at y=1/3.
    assert (1, 3-9, 9) == (1, -2*3, 3**2)
    y = Q(1, 3)
    assert y*(1-y)/(2*(1+3*y)) == Q(1, 18)
    typ = {e: (r(e), r(e[::-1])) for e in PAIRS}
    types = sorted(set(typ.values()))
    assert len(types) == 17
    D = {}
    for e, x, y in product(MARKS, PAIRS, PAIRS):
        n, b, d = losses(e, x, y)
        assert b >= 0 and d == b + r(x[::-1]) + r(y[::-1])
        assert d >= -1
        if d < 0:
            assert sorted((r(x), r(y))) == [1, 2] and n == 2
        u, v = h(x), h(y)
        if max(u, v) == 1 and min(u, v) < 0:
            assert b >= 1
        if u == v == 1:
            assert n <= 2
        assert 16*b >= max(0, -u)*(4-rebate4(y)) + max(0, -v)*(4-rebate4(x))
        if r(e) == 1:
            key = typ[x], typ[y]
            D[key] = min(d, D.get(key, 100))
    assert len(D) == 17**2 and len(MARKS)*len(PAIRS)**2 == 102152
    count = 0
    for a, b, c, f in product(types, repeat=4):
        # The two stars are first in their respective pairs.
        terms = (D[a, c], D[b, f], D[a[::-1], b[::-1]], D[c[::-1], f[::-1]])
        if sum(terms) < 0:
            assert sorted(terms) == [-1, 0, 0, 0]
            assert (-2, -2) in (a, b, c, f)
            assert any(2 in e for e in (a,b,c,f))
            assert sum(map(sum, (a, b, c, f))) <= -3
            count += 1
    assert count == 52
    print("PASS 102152 marked triangles, 83521 pairs of marks, 52 negative size patterns")

    nonnegative = [e for e in PAIRS if h(e) >= 0]
    assert len(nonnegative) == 38
    big = []
    for e, x, y in product(nonnegative, repeat=3):
        n = largest(e, x, y)[0]
        if n > 4:
            big.append((e, x, y))
            assert n == 8
    assert set(big) == {(FULL, FULL[::-1], FULL), (FULL[::-1], FULL, FULL[::-1])}
    assert all(largest(FULL, FULL, y)[0] == 0 for y in PAIRS)
    print("PASS", len(nonnegative)**3, "nonnegative triangles, only full cycles exceed four")


def profile_cap(M, p, q, S):
    a = 2*(M-1-p)+S
    first = a//4+Q(int(a % 4 == 3), 4)
    return min(first, M-1-p-Q(q, 4))


def dual(M, c, lam, common=False):
    # Maximize the remainder separately for each incoming score.
    best = {}
    for p in range(M):
        for S in range(1, 2*(M-1)-p+1):
            a = 2*(M-1-p)+S
            assert max(k + Q((a-4*k)//3, 4) for k in range(a//4+1)) == (
                a//4+Q(int(a % 4 == 3), 4))
            for q in range(4*(M-1-p)+1):
                f = p-q-S
                charge = (p-Q(M-2,2))/2 if common else (p-profile_cap(M,p,q,S))/4
                B = p*(f-Q(1, 2))+q*charge
                v = f-S-c-lam*B
                if p == 0:
                    assert v < 0
                elif f not in best or v > p*best[f]:
                    best[f] = v/p
    assert lam >= 0
    for f, t in combinations_with_replacement(best, 2):
        if f+t <= 1:
            assert best[f]+best[t] <= 0
    if M in (18,19):
        print("PASS potential upper bound at", M, "=", c)


def profiles():
    for M in range(2,9):
        c, lam, den = {5:(-30,28,53), 6:(-2,1,4), 7:(-6,4,13),
                       8:(-30,11,75)}[max(M,5)]
        dual(M, Q(c,den), Q(lam,den), common=True)
    print("PASS common-neighbor degree bounds for 2 through 8 parts")
    lam = Q(28, 213)
    for M in range(2,19):
        for q in range(4*(M-1)+1):
            cap = profile_cap(M,0,q,0)
            assert cap <= 8 and -q <= -lam*q*cap/4
        dual(M, -Q(2, 213), lam)
    assert 8*lam/4 < 1
    dual(19, Q(46, 813), Q(100, 813))
    # Vertex profiles (multiplicity, p, H, S, expected B).
    rows = ((551, 4, 4, 1, 10), (208, 8, -1, 1, -Q(53, 4)), (54, 10, -6, 1, -51))
    obj = loss = 0
    F, U = [], []
    for m, p, H, S, B in rows:
        q = p-H
        assert 0 <= p <= 18 and 0 <= q <= 4*(18-p) and 1 <= S <= 36-p
        cap = profile_cap(19, p, q, S)
        assert B == p*(H-S-Q(1, 2)) + q*(p-cap)/4
        F.append(H-S)
        U.append(cap)
        obj += m*(H-2*S)
        loss += m*B
    assert Q(obj, sum(t[0] for t in rows)) == Q(46, 813) and loss == 0
    assert 551*4 == 208*8+54*10 and F == [3, -2, -7]
    assert 2*F[0] > 1 and F[0]+F[1] == 1 and F[0]+F[2] <= 1
    assert U == [7, 5, 4] and 8 > max(U[1:])
    print("PASS M=19 profile objective 46/813, eight required full masks exceed cap five")

    # A strictly positive objective in the *relaxed* continuum problem.
    total = bound = 0
    for m, p, q in [(Q(2, 3), Q(1, 10), 0), (Q(1, 3), Q(1, 5), Q(3, 10))]:
        s = Q(1, 100)
        f = p-q-s
        cap = min((2*(1-p)+s)/4, 1-p-Q(q, 4))
        assert 0 <= q <= 4*(1-p) and 0 <= s <= 2-p
        bound += m*(p*f+q*(p-cap)/4)
        total += m*(p-q-2*s)
    assert Q(2, 3)*Q(1, 10) == Q(1, 3)*Q(1, 5)
    assert Q(9, 100)-Q(11, 100) < 0 and bound < 0 and total == Q(1, 75)
    print("PASS continuum profile relaxation, feasible objective", total)


# Blocks ordered cyclically A, B, C. B splits into B0,...,B4, B0 splits again.
GROUPS = ("A", "C", "B1", "B2", "B3", "B4", "R0", "R1", "R2", "R3", "R4")
N = {g: 900 if g == "A" else 200 for g in GROUPS}
P = dict(zip(GROUPS, [20899,20201,4197,4209,4191,4203]+[1000]*5))
W = {"N"+g: N[g] for g in GROUPS}
W.update({"P"+g: P[g] for g in GROUPS})
W.update({"U"+str(i): 15 for i in range(5)})
M = sum(W.values())


def path(g):
    if g in ("A", "C"):
        return (0,) if g == "A" else (2,)
    return (1, int(g[1])) if g[0] == "B" else (1, 0, int(g[1]))


def precedes(g, t):
    for a, b, m in zip(path(g), path(t), (3, 5, 5)):
        if a != b:
            return 1 <= (b-a) % m <= m//2
    raise AssertionError("groups must differ")


def edge(i, j):
    # On a P or U block's diagonal this assumes i precedes j in the interval.
    if i == j:
        return ZERO if i[0] == "N" else FLAT
    if i[0] == "U" and j[0] == "U":
        return FLAT if i < j else FLAT[::-1]
    if i[0] == "U":
        return edge(j, i)[::-1]
    if j[0] == "U":
        if i == "NA" or i == "NR"+j[1]:
            return FULL[::-1]
        if i == "PR"+j[1]:
            return FULL
        return FLAT
    a, g, b, t = i[0], i[1:], j[0], j[1:]
    if g == t:
        return MARK if a == "N" else MARK[::-1]
    if not precedes(g, t):
        return edge(j, i)[::-1]
    if (g, t) == ("A", "B1") and a == "N":
        return THIN if b == "N" else ZERO
    return FULL[::-1] if a == b else FULL


def check_rows():
    assert len(W) == 27 and M == 65875
    assert all(precedes(a, b) != precedes(b, a) for a, b in combinations(GROUPS, 2))
    for i, j in product(W, repeat=2):
        e = edge(i, j)
        assert e in PAIRS
        if i == j:
            assert r(e) == r(e[::-1])
        else:
            assert edge(j, i) == e[::-1]
        assert (h(e) == 1) == (i[1:] == j[1:] and {i[0], j[0]} == {"N", "P"})

    S, F, p, q = {}, {}, {}, {}
    for i in W:
        S[i] = sum(W[j]*r(edge(i, j)) for j in W)
        F[i] = sum(W[j]*r(edge(j, i)) for j in W)
        p[i] = sum(W[j] for j in W if h(edge(i, j)) == 1)
        q[i] = sum(W[j]*max(0, -h(edge(i, j))) for j in W)
        assert S[i]+F[i] == p[i]-q[i]
    assert [S["N"+g] for g in GROUPS] == [2759, 19799, 195, 3807, 3789, 3801]+[598]*5
    assert {S[i] for i in W if i.startswith("P")} == {2}
    assert {S[i] for i in W if i.startswith("U")} == {200}
    assert S["NA"] == 2759 and S["NB1"] == min(S["N"+g] for g in GROUPS) == 195
    total = sum(W[i]*S[i] for i in W)
    assert total == sum(W[i]*F[i] for i in W)
    assert Q(total, M*M) == Q(380004, 173580625)
    print("PASS graphon weights", M, "minimum row", Q(min(S.values()), M),
          "average row", Q(total, M*M), "mean(H-2S) 0")
    return S, F, p, q


def check_cube(x, y):
    # Directly test a maximizing set of points, also after changing the
    # distinguished mark on a triangle with two marks.
    n, c = largest(MARK, x, y)
    points = [v for i, v in enumerate(POINTS) if c >> i & 1]
    assert n == len(points)

    def test(e, u, v, cube):
        assert largest(e, u, v)[0] == n
        for (a, b, d), (A, B, D) in product(cube, repeat=2):
            assert not (d == D and arc(e[0], a, A) and arc(u[0], b, B))
            assert not (b == B and arc(e[1], a, A) and arc(v[0], d, D))
            assert not (a == A and arc(u[1], b, B) and arc(v[1], d, D))

    test(MARK, x, y, points)
    if h(x) == 1:
        test(x, MARK, y[::-1], [(b, a, d) for a, b, d in points])
    if h(y) == 1:
        test(y[::-1], x[::-1], MARK[::-1], [(d, b, a) for a, b, d in points])


def check_marks(S, F, p, q):
    cases = {}
    loss = 0
    for g in GROUPS:
        i, j = "N"+g, "P"+g
        B = D = 0
        for k in W:
            x, y = edge(i, k), edge(j, k)
            n, b, d = losses(MARK, x, y)
            expected = -1 if k == "NB1" else 2 if k.startswith("U") else 0
            assert d == (expected if g == "A" else 0)
            cases[x, y] = n, b, d
            if k == j:
                assert losses(MARK, x, y[::-1]) == (n, b, d)
                cases[x, y[::-1]] = n, b, d
            if h(x) == 1 or h(y) == 1:
                # Relabelling to distinguish the second mark preserves the maximum.
                assert k == i or k == j
                assert largest(MARK, x, y)[0] == (6 if k == i else 3)
                assert d == 0
            B += W[k]*b
            D += W[k]*d
        assert D == F[i]+F[j]+B == (-50 if g == "A" else 0)
        loss += W[i]*W[j]*B
        # In a finite copy omit the actual endpoints from the third-vertex sum.
        omitted = [losses(MARK, edge(i, k), edge(j, k)) for k in (i, j)]
        assert [t[1:] for t in omitted] == [(1, 0), (0, 0)]
        assert F[i]+F[j]-r(edge(i, i))-r(edge(j, j))+B-1 == D+1 <= 1
    assert len(cases) == 10
    print("PASS all marked pairs, integrated outgoing loss -50/65875 on A, 0 elsewhere")
    for (x, y), value in cases.items():
        check_cube(x, y)
        assert value == losses(MARK, x, y)
    # Check continuum LP constraints and two ways of counting marked wedges.
    assert sum(W[i]*p[i]*F[i] for i in W)+loss == -50*N["A"]*P["A"]
    cap = {i: min(Q(2*(M-p[i])+S[i], 4), M-p[i]-Q(q[i], 4)) for i in W}
    assert sum(W[i]*q[i]*(p[i]-cap[i])/4 for i in W) <= loss
    assert sum(Q(W[i]*q[i], 2)*(p[i]-Q(M, 2)) for i in W) <= loss
    wedge = sum(W[i]*p[i]**2 for i in W)
    assert wedge == sum(N[g]*P[g]*(N[g]+P[g]) for g in GROUPS)
    assert M*wedge >= sum(W[i]*p[i] for i in W)**2
    assert 4*sum(N[g]*P[g] for g in GROUPS) <= M*M
    two_marks_negative = sum(W[j]*W[k]*sum(W[i] for i in W
                             if h(edge(i, j)) == h(edge(i, k)) == 1)
                             for j, k in product(W, repeat=2) if h(edge(j, k)) < 0)
    assert two_marks_negative == sum(P[g]*N[g]**2 for g in GROUPS)
    print("PASS endpoint, loss, marked-wedge, two-mark negative and Cauchy bounds")


def maximum(i, j, k):
    # For i=j fix the two points in increasing order. Include every position of k.
    e, x, y = edge(i, j), edge(i, k), edge(j, k)
    options = [(x, y)]
    if i == j == k:
        options.extend([(x, y[::-1]), (x[::-1], y[::-1])])
    elif k == i:
        options.append((x[::-1], y))
    elif k == j:
        options.append((x, y[::-1]))
    values = {largest(e, a, b)[0] for a, b in options}
    assert len(values) == 1
    return values.pop()


def blocks(scores):
    from collections import Counter
    assert len(W) == 27 and M == 65875
    assert all(edge(i, j) in PAIRS and edge(i, j) == edge(j, i)[::-1]
               for i, j in combinations(W, 2))
    assert all(r(edge(i, i)) == r(edge(i, i)[::-1]) for i in W)
    assert min(scores.values()) == 2
    assert all(scores["P"+g] == 2 for g in GROUPS)
    data, upper = {}, {}
    counts = Counter()
    for i, j in combinations_with_replacement(W, 2):
        ns = {k: maximum(i, j, k) for k in W}
        data[i, j] = {k: ns[k]-4+r(edge(i, k))+r(edge(j, k)) for k in W}
        v = sum(W[k]*data[i, j][k] for k in W)
        assert v == scores[i]+scores[j]+sum(W[k]*(ns[k]-4) for k in W)
        upper[i, j] = v
        e = edge(i, j)
        counts[min(e, e[::-1]), (v > 0)-(v < 0)] += 1
        if i == j == "PA":
            assert {n: sum(W[k] for k in W if ns[k] == n) for n in set(ns.values())} == {
                0: 22000, 3: 900, 4: 42975}
            assert v == -88896 and ns[i] == 4 and r(e) == 0
            assert 2+8-2*ns[i]-2*r(e) == 2
        if i == "NR0" and j == "NR1":
            assert {n: sum(W[k] for k in W if ns[k] == n) for n in set(ns.values())} == {
                0: 63400, 4: 2075, 8: 400}
            assert ns[i]+ns[j] == 8
            assert 15 in e and 8-ns[i]-ns[j]-r(edge(i,i))-r(edge(j,j)) == 4
    assert len(data) == 378 and sum(v < 0 for v in upper.values()) == 284
    assert counts == Counter({(FULL[::-1], -1): 228, (FULL[::-1], 1): 5,
        (FLAT, -1): 56, (FLAT, 1): 65, (MARK, 0): 10, (MARK, 1): 1,
        (ZERO, 1): 12, (THIN[::-1], 1): 1})
    assert min(upper.values()) == upper["NR0", "NR1"] == -250804
    print("PASS 378 block pairs, 284 negative, worst excess", Q(-250804, 16*M))

    tests = [("NA", "NR2"), ("NA", "PR2"), ("NB1", "PB4"), ("NR2", "NR4")]
    corrections = []
    for i, j in tests:
        assert 15 in edge(i, j)
        corrections.append(8-maximum(i, j, i)-maximum(i, j, j)
                           -r(edge(i, i))-r(edge(j, j)))
    combined = [sum(data[t][k] for t in tests) for k in W]
    assert max(combined) == -4 and corrections == [4, 2, 6, 4]
    assert 4*len(W) > sum(corrections)
    print("PASS arbitrary block masses, maximum column sum -4, finite correction +16")

    # Sharp max-min of the linear upper bounds, allowing zero block weights
    # in the closure but keeping every row. The dual uses only unmarked pairs.
    dual = {("NA", "NA"): 49245*5, ("NA", "PB3"): 6382*5,
            ("NC", "PA"): 61534*5, ("NB2", "PA"): 1648*5}
    for s in range(5):
        dual["NC", "PR"+str(s)] = 22922
        for prefix, coeff in (("NR", 97914), ("PR", 26361)):
            i, j = sorted((s, (s+1) % 5))
            dual[prefix+str(i), prefix+str(j)] = coeff
    assert len(dual) == 19 and min(dual.values()) > 0 and sum(dual.values()) == 1330030
    assert all(h(edge(*p)) <= 0 for p in dual)
    value = -Q(247112, 133003)
    assert max(Q(sum(v*data[t][k] for t, v in dual.items()), sum(dual.values()))
               for k in W) == value
    weights = dict(zip(W, [0,61688,112856,0,0,59237]+[0]*5+
                       [0,56200,0,128436,0,0]+[34128]*5+[121594]*5))
    assert len(weights) == 27 and min(weights.values()) == 0
    assert sum(weights.values()) == 1197027
    assert min(Q(sum(weights[k]*row[k] for k in W), sum(weights.values()))
               for row in data.values()) == value
    assert Q(1,2)+value/16 == Q(51057,133003)
    print("PASS sharp linear reweighting bound", value, "midpoint", Q(1, 2)+value/16)


if __name__ == "__main__":
    local()
    matching_table()
    profiles()
    rows = check_rows()
    check_marks(*rows)
    blocks(rows[0])
