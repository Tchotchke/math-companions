#!/usr/bin/env python3
"""Integer and rational certificates for Turan densities of 3-graph cliques.
Python 3.9+, with assertions enabled. No input files or external dependencies.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations as comb, combinations_with_replacement as cwr
from itertools import permutations, product
from math import comb as choose, prod, lcm

if not __debug__:
    raise RuntimeError("Enable assertions.")

DELTA5 = F(43670576221782906453459758609438249,
           11316583167293870238962594676087915235469273088)
FINITE5 = F(11321975947459523074015704063195277,
            2933928969298410802694006027133903949936478208)
EXAMPLE5 = F(23487, 2612182106299040000)
SCALED5 = F(43670576221782906453459758609438249,
            707286447955866889935162167255494702216829568)
DELTA6 = F(6385899251464286271003160466735163367140203,
           171255930469427169175302747524352070401417829933946560125)
CEILING = F(642827257939177921, 159549025104117261891216000000)


# Index for the manuscript cross-check. Bibliographic and typesetting
# metadata are kept separate from assertions about mathematical quantities.
THEOREMS = {"bounds": 1, "small": 2, "transport": 3, "equal": 4, "barriers": 5}
PROPOSITIONS = {"scale": 1}
BIBLIOGRAPHY = {
    "BHS": "5 3 5 104 2023 451 460 2205.13905 2205.13905",
    "Caen": "16 1983 5 10", "Goodman": "66 1959 778 783",
    "Keevash": "2011 392 2011 83 139", "MZ": "3 17 2026 2612.29241 1 2612.29241 1",
    "S81": "36 1981 5 22 26", "S95": "11 1995 179 199",
    "T41": "48 1941 436 452", "T61": "6 1961 417 423", "T70": "1970 423 434",
}
# Ma-Zhao theorem number, page geometry, open target and Python version.
METADATA = ("1.1", "2.1", "3.1", "6.3", "92", "85", "1.5", "3.99", "3.9")
OMITTED_PAIRS = ("00", "11", "05", "13", "24")
STAIR_PAIRS = ("04", "23", "45")


# Red probabilities in Ma--Zhao v1, Sec. 2.1. Order X1 X2 X3 Y1 P Q S
# U2 V2 Z2 U3 V3 Z3. Lowercase entries are free pairs, including QS.
MZ_ROWS = (
    "RRRRBBBBBRBBR", "RRRBRRRRRBBBR", "RRRBRRRBBRRRB",
    "RBBRByBBBBBBB", "BRRBBRRRRRRRR", "BRRyRRsRRRRRR", "BRRBRsRRRRRRR",
    "BRBBRRRBRuBBR", "BRBBRRRRBRBBR", "RBRBRRRuRBRRB",
    "BBRBRRRBBRBRu", "BBRBRRRBBRRBR", "RRBBRRRRRBuRB")
MZ_SLOTS = "CAACCAAAAAAAABDE"
# Rounded mantissas and their powers of ten, in printed row order.
COMPARISON = (("5.037", -22, "3.223", -23), ("8.013", -19, "5.041", -21),
              ("3.859", -12, "3.729", -14), ("7.66", 9, "1.16", 9),
              ("4.82", 6, "7.40", 6))


def mz_edge(t, colors):
    # Three pair bits in order 01,02,12. B,D,E follow all 13 old classes.
    if t[2] < 13:
        return t == (0, 1, 2) or len(set(colors)) > 1
    a, b, c = (MZ_SLOTS[i] for i in t)
    if a == b == c:
        return False
    if a == b:
        if a in 'AC':
            return c != ('D' if (a == 'A') == colors[0] else 'B')
        return c != {'B': 'C', 'D': 'E', 'E': 'A'}[a]
    if b == c:
        return a != {'B': 'C', 'D': 'E', 'E': 'A'}[b]
    return True


def mz_freeness():
    # Allow arbitrary colours on every free pair of physical positions.
    # Reject a multiset early if a single triple has no allowed colouring.
    assert len(MZ_ROWS) == 13 and all(len(row) == 13 for row in MZ_ROWS)
    assert all(MZ_ROWS[i][j] == MZ_ROWS[j][i] for i, j in comb(range(13), 2))
    assert {i for i, c in enumerate(MZ_SLOTS) if c == 'C'} == {0, 3, 4}
    palette = {'R': (1,), 'B': (0,), 's': (0, 1), 'y': (0, 1), 'u': (0, 1)}
    choices = {(i, j): palette[MZ_ROWS[i][j]] if j < 13 else (0,)
               for i, j in cwr(range(16), 2)}
    possible = {t for t in cwr(range(16), 3)
                if any(mz_edge(t, z) for z in product(*(choices[p] for p in comb(t, 2))))}
    for k, size in ((5, 13), (6, 16)):
        pairs = list(comb(range(k), 2))
        tests = [(t, [pairs.index(p) for p in comb(t, 2)]) for t in comb(range(k), 3)]
        for labels in cwr(range(size), k):
            if not all(t in possible for t in comb(labels, 3)):
                continue
            triples = [(tuple(labels[i] for i in t), indices) for t, indices in tests]
            for z in product(*(choices[p] for p in comb(labels, 2))):
                assert not all(mz_edge(t, (z[i], z[j], z[l])) for t, (i, j, l) in triples), labels


def reweighted(r, x):
    d = 76*(161+r)*x*x
    y, q, s = F(1, 2)-79*x, 76*x+d, F(1, 2)-(164+r)*x-d
    f = ((161+r)*x+d)/y
    weights = [3*x]*3+[y, r*x, q, s]+[15*x, 29*x, 35*x]*2
    assert 0 < f < 1 and min(weights) >= 0 and sum(weights) == 1
    prob = {'R': 1, 'B': 0, 's': 0, 'y': 1-f, 'u': F(3, 5)}
    red = [[prob[c] for c in row] for row in MZ_ROWS]
    err = [sum(a*b for a, b in zip(row, weights))-F(1, 2) for row in red]
    assert (err[3], err[6]) == (d-q*f, -d)
    assert all(i in (3, 6) or not w*err[i] for i, w in enumerate(weights))
    gain = 162*x**3-3*(y*(d-q*f)**2+s*d*d)
    total = F(0)
    for i, j, k in product(range(13), repeat=3):
        a, b, c = red[i][j], red[j][k], red[k][i]
        mixed = 1-a*b*c-(1-a)*(1-b)*(1-c)
        total += weights[i]*weights[j]*weights[k]*(mixed+({i, j, k} == {0, 1, 2}))
    assert total == F(3, 4)+gain
    if r == 0:
        assert F('8.01289e-19') < gain < F('8.01290e-19')
        return gain
    assert r == 76 and weights[0]+y+weights[4] == F(1, 2)
    # V has mass 2/5. Three internal slots and five arrows each
    # contribute to the complement independently of redirected colours.
    gain6 = 1-(1-total)*F(2, 5)**3-F(3+3*5, 125)-F(21, 25)
    assert gain6 == F(8, 125)*gain and F('5.04105e-21') < gain6 < F('5.04106e-21')
    return gain6


def comparisons():
    mz_freeness()
    five = reweighted(0, F(1, 3700000))
    six = reweighted(76, F(1, 8000000))
    print("Reweighted Ma-Zhao excesses", five, six)
    assert 16 * DELTA5 == SCALED5 > F('6.1743832853e-11')
    assert DELTA5 > F('3.8589895533e-12') > FINITE5 > F('3.85898093169e-12')
    assert DELTA6 > F('3.7288631e-14')
    assert CEILING < min(F('4.029026549e-12'), DELTA5 * F('1.0441'))
    assert (CEILING/DELTA5-1)*100 < F('4.41')
    assert (F(143693, 141375)-1)*100 < F('1.65')
    # Ma and Zhao, (3). Bracket the unique zero of the scaled derivative.
    assert 389*152 == 59128 and 2*389+632 == 1410
    c = F(3, 2) * 59128**2

    def derivative(x):
        return 486 * (1 - 632*x)**2 - c*x*(4 - 1896*x)
    lo, hi = F(0), F(1, 1410)
    for _ in range(80):
        mid = (lo + hi) / 2
        if derivative(mid) > 0:
            lo = mid
        else:
            hi = mid
    assert derivative(lo) > 0 > derivative(hi)
    for a, b in ((lo, hi), (hi, lo)):
        bound = 162*a**3 - c*b**4 / (1 - 632*b)
        assert F('5.0365e-22') < bound < F('5.0366e-22')
        assert F('3.2233e-23') < bound*8/125 < F('3.2234e-23')
        rows = ((bound, bound*8/125), (five, six), (DELTA5, DELTA6),
                (DELTA5/bound, DELTA6*125/(8*bound)), (DELTA5/five, DELTA6/six))
        for (u, v), (a5, e5, a6, e6) in zip(rows, COMPARISON):
            for value, mantissa, exponent in ((u, a5, e5), (v, a6, e6)):
                places = len(mantissa.split('.')[1])
                assert abs(value/F(10)**exponent-F(mantissa))*2*10**places < 1
    print("Theorem 1. Scaling gain", 16 * DELTA5)


# Section 2. A one in RED means red. A one in OMIT forbids the T triple.
RED = '111001 110110 101101 011010 010111 101010'.split()
OMIT = '100001 010100 000010 010000 001000 100000'.split()
DOUBLE = {0, 3, 5}

# Each bit j marks BLUE to Q_j, on BOTH sides.
SMALL = ([64, 61, 139, 79, 143, 81], 29,
         [(458, 21456), (6, 1864), (104, 30430), (416, 11639), (284, 27264), (145, 37582)],
         [(327, 41504), (246, 37022), (173, 22726), (315, 28555)],
         [68, 35, 56, 4, 13, 63, 24, 10, 18])


DENSE = ([81, 76, 174, 98, 179, 102], 37,
         [(385, 36998), (270, 66303), (368, 23250), (85, 58553), (41, 30976)],
         [(359, 25879), (236, 55147), (475, 53495), (178, 70606), (317, 10390)],
         [40, 48, 58, 19, 36, 82, 7, 85, 16])


def stairs5():
    # Blocks 2,3 have 18 thin strips each and blocks 4,5 have 36.
    l, r, h = 18, 36, 12
    a, b, c, d, e, f = 215477866, 195905665, 465694541, 265977415, 485266641, 270365736
    u, v, w = 416394, 791466, 725626
    jump = a+(v+w)//2
    V = ([a, b]+[u]*l+[c-l*u]+[u]*l+[d-l*u]+[v]*h+[w]*(r-h) +
         [e-h*v-(r-h)*w]+[w]*(r-h)+[jump]+[v]*(h-1)+[f-(r-h)*w-jump-(h-1)*v])
    labels = [(i, j) for i, k in enumerate((0, 0, l, l, r, r)) for j in range(k+1)]
    assert len(labels) == len(V) and sum(V) == a+b+c+d+e+f

    def red(x, y):
        (i, j), (p, q) = sorted((x, y))
        if (i, p) == (0, 4):
            return str(int(q < h))
        if (i, p) == (2, 3):
            return str(int(j+q >= l))
        if (i, p) == (4, 5):
            return str(int(j+q >= r))
        return RED[i][p]

    core = ([''.join(red(x, y) for y in labels) for x in labels],
            [''.join(OMIT[i][j] for j, _ in labels) for i, _ in labels],
            {k for k, (i, _) in enumerate(labels) if i in DOUBLE})
    m, t, A, H, Y = 218, 10**8, 670348308, 335368553, 1795603255
    b = F(H, m)
    return core, V, t, [Y]*m, m*Y+t+A-sum(V)-b, (A+b)/m


def check_five(n, present):
    # For an ordered prefix i <= j, store completing labels k >= j.
    mask = [[0]*n for _ in range(n)]
    for i, j, k in present:
        mask[i][j] |= 1 << k
    count = 0
    for i, j, k in cwr(range(n), 3):
        # All completions k <= l <= m. A missing prefix blocks every extension.
        count += choose(n-k+1, 2)
        if (i, j, k) not in present:
            continue
        choices = mask[i][j] & mask[i][k] & mask[j][k] & (-1 << k)
        # Each allowed l completes a four-clique. Test all m >= l in one AND.
        while choices:
            bit = choices & -choices
            l = bit.bit_length()-1
            if choices & mask[i][l] & mask[j][l] & mask[k][l]:
                raise AssertionError(('five-clique extension', i, j, k, l))
            choices -= bit
    assert count == choose(n+4, 5)
    return count


def unit5(second):
    totals, widths, cuts = (([52, 48, 114, 65, 118, 66], [57, 56, 3, 2, 1], 38) if second
                            else ([53, 48, 113, 64, 118, 66], [59, 58, 4, 3, 2, 1], 9))
    ends = sorted(widths + [totals[5]])
    strips = [[totals[0]], [totals[1]], [1, totals[2]-1], [1, totals[3]-1],
              [1]*len(widths)+[totals[4]-len(widths)],
              [b-a for a, b in zip([0]+ends, ends)]]
    assert list(map(sum, strips)) == totals
    labels = [(i, j) for i, row in enumerate(strips) for j in range(len(row))]

    def red(x, y):
        (i, j), (p, k) = sorted((x, y))
        if (i, p) == (2, 3):
            return str(int(j+k > 0))
        if (i, p) == (4, 5):
            return str(int(ends[k] > (widths+[0])[j]))
        if (i, p) == (0, 4):
            return str(int(k < 2))
        return RED[i][p]
    core = ([''.join(red(x, y) for y in labels) for x in labels],
            [''.join(OMIT[i][p] for p, _ in labels) for i, _ in labels],
            {j for j, (i, _) in enumerate(labels) if i in DOUBLE})
    h = sum(totals)-24
    Y = [h-1-(i < cuts) for i in range(164)]
    return core, sum(strips, []), 24, Y, sum(Y)+163-h, 1


def count5(core, V, t, Y, S, Q, matched=False):
    """Enumerate all parent triples, grouping equal-weight matched indices.
    Use one further index group for the shorter Y rows of the unit examples.
    """
    R, K, D = core
    c = len(V)
    for table in R, K:
        assert len(table) == c and all(len(row) == c for row in table)
        assert all(table[i][j] == table[j][i] in '01' for i, j in cwr(range(c), 2))
    if matched:
        groups = Counter(Y)
        assert min(groups.values()) >= 5
        Y = [(1 << i, v) for i, v in enumerate(Y)]
        S = [((1 << len(Y))-1, S)]
        Q = [Q]*len(Y)
    rows = Y+S
    v = [w for _, w in rows]
    s = c+1+len(Y)
    q = s+len(S)
    weights = V+[t]+v+Q
    n, N = len(weights), sum(weights)
    assert all(0 <= mask < 1 << len(Q) for mask, w in rows)
    assert min(weights) > 0 and N == int(N)
    N = int(N)

    def red(i, j):
        if j < c:
            return R[i][j] == '1'
        if i < c:
            return j >= s
        if i == c:
            return c < j < s
        if j < q:
            return (i < s) == (j < s)
        if i < q:
            return not (rows[i-c-1][0] >> (j-q) & 1)
        return i != j
    colors = [[red(min(i, j), max(i, j)) for j in range(n)] for i in range(n)]

    def edge(i, j, k):
        if k == c:
            return K[i][j] == '0' if j < c else i in D
        return not (colors[i][j] == colors[i][k] == colors[j][k])
    assert all(not edge(i, i, i) for i in range(n))
    if matched:
        ids = {i: j for j in range(len(Y)) for i in (c+1+j, q+j)}
        by_weight = [[i for i, (_, v) in enumerate(Y) if v == w] for w in groups]

        def sample(indices):
            return list(range(c+1))+[c+1+j for j in indices]+[s]+[q+j for j in indices]
        tests = sample(range(5))
        labels = sample(sorted(i for block in by_weight for i in block[:3]))
    else:
        labels = tests = list(range(n))
    present = {(i, j, k) for i, j, k in cwr(range(len(tests)), 3)
               if edge(tests[i], tests[j], tests[k])}
    five = check_five(len(tests), present)
    if not matched:
        arrows = {(i, j) for i in labels for j in labels
                  if i != j and tuple(sorted((i, i, j))) not in present}
        triples = set(comb(labels, 3))-present
        if N == 260929:
            assert (len(arrows), len(triples)) == (269, 840)
    scale = lcm(*(x.denominator for x in weights))
    w = [int(scale*x) for x in weights]
    total = missing = 0
    for i, j, k in cwr(labels, 3):
        mult = 1 if i == k else 3 if i == j or j == k else 6
        if matched and k > c:
            used = {ids[a] for a in (i, j, k) if a in ids}
            for block in by_weight:
                subset = [a for a in block[:3] if a in used]
                if subset != block[:len(subset)]:
                    mult = 0
                    break
                mult *= choose(len(block), len(subset))
        mass = mult*w[i]*w[j]*w[k]
        total += mass
        if not edge(i, j, k):
            missing += mass
    assert total == (scale*N)**3
    delta = F(1, 4)-F(missing, total)
    z, y = sum(V), sum(x for _, x in Y)
    A, h, B = F(N, 2)-y-t, z-t, N-2*y-2*t-sum(Q)
    d = [sum(x for x, r in zip(V, row) if r == '0') for row in R]
    cover = sum(V[i]*V[j] for i, j in product(range(c), repeat=2) if K[i][j] == '1')
    G = t*(sum(x*b for x, b in zip(V, d))-cover)+t*t*sum(V[i] for i in D)
    G -= t*(A+t)**2+sum(x*(A-b)**2 for x, b in zip(V, d))
    W = [[1 if mask >> j & 1 else -1 for j in range(len(Q))]+[sign]
         for block, sign in ((Y, 1), (S, -1)) for mask, _ in block]
    a = Q+[B]
    b = [sum(x*y for x, y in zip(row, a)) for row in W]
    target = [h+sum(Q)-2*x for x in Q]+[h-B]
    e = [r-sum(x*y for x, y in zip(v, col)) for r, col in zip(target, zip(*W))]
    assert e[-1] == 0
    errors = [2*sum(x for x, r in zip(weights, row) if r)-N for row in colors]
    assert errors == [2*(A-x) for x in d]+[-2*(A+t)]+[-x for x in b]+e[:-1]
    H = sum(x*r*r for x, r in zip(v, b))+sum(x*r*r for x, r in zip(a, e))
    C = sum(x*r for x, r in zip(a, target))
    assert C == sum(x*r for x, r in zip(v, b))+sum(x*r for x, r in zip(a, e))
    assert C**2 <= (sum(v)+sum(Q))*H
    assert 4*delta*N**3 == 3*(4*G-H) > 0
    assert A > 0 and 0 < sum(Q) <= 2*A and G/A**3 <= F('0.0083')
    assert h/A >= F('2.678') > F(8, 3) and (h/A >= F('2.68')) == (N != 143693)
    if not matched:
        assert five == 142506
    print("K5", n, "labels, N", N, "five-multisets", five, "excess", delta)
    if N == 260929:
        assert (n, A, h, G, B) == (26, F(401, 2), 538, 65860, 110)
        assert b == [1]*10 and abs(det(W)) > 0
        assert H == 260333 and h/A == F(1076, 401) and G/A**3 == F(526880, 64481201)
        assert missing == 4441268793433942
        assert delta == F(9321, 4*N**3) > F('1.3117e-13')
    elif N == 432735:
        assert 4*delta*N**3 == 252291
        assert n == 26 and delta == F(84097, 108045032598220500) > F('7.7835e-13')
    elif N == 784423715796:
        assert (n, c, five) == (552, 114, 286243776) and delta == FINITE5
    else:
        assert scale == 1 and A == F(327, 2) == F("163.5")
        assert five == {143693: 376992, 143963: 278256}[N]
        assert (n, h, 4*G, H, 4*delta*N**3) == {
            143693: (350, 438, 143282, 143279, 9), 143963: (348, 439, 143785, 143780, 15)}[N]
    print("  h/A, G/A^3", h/A, G/A**3)
    return N


def profiles5():
    # Evaluate the unsplit count with the same omission matrix as count5.
    def core(v, t, A):
        d = [sum(x for x, c in zip(v, row) if c == '0') for row in RED]
        cost = sum(v[i]*v[j] for i, j in product(range(6), repeat=2) if OMIT[i][j] == '1')
        G = sum(x*(t*b-(A-b)**2) for x, b in zip(v, d))
        G += t*t*sum(v[i] for i in DOUBLE)-t*(cost+(A+t)**2)
        return G, d, cost

    v = (6, 6, 12, 6, 12, 6)
    m, t, A, q, h = 1200, 1, 18, 18, 47
    G, d, cost = core(v, t, A)
    assert sum(v) == 48 == t+h and d == [A]*6 and cost == 504
    assert G == (48*18-504)+18-19**2 == 17
    y, s = 47*m, 47*m-29
    N = sum(v)+t+y+s+q
    assert N == 94*m+38 == 2*(A+y+t)
    assert F(h, A) == F(47, 18) < F(8, 3)
    # Red mass errors on a Y row, S, and a Q column, respectively.
    err = (y+t+q-F(q, m)-N//2, s+sum(v)-N//2,
           sum(v)+q-F(q, m)+y-h-N//2)
    assert err == (-F(q, m), 0, -F(q, m))
    loss = sum(a*e**2 for a, e in zip((y, s, q), err))
    assert loss == (47*m+18)*F(18, m)**2
    assert 3*(G-loss)/N**3 == EXAMPLE5 > 0
    print("Worked example", EXAMPLE5)

    # Recover the parent masses and exterior directly from the 552 labels.
    _, strips, t, Y, s, Q = stairs5()
    cuts = [0, 1, 2, 21, 40, 77, 114]
    v = [sum(strips[a:b]) for a, b in zip(cuts, cuts[1:])]
    m, y, q = len(Y), sum(Y), len(Y)*Q
    h = sum(v)-t
    N = sum(v)+t+y+s+q
    A = N/2-y-t
    assert N == 784423715796 and A == 670348308 and m == 218
    b = q-A
    assert b == F(335368553, m) and set(Y) == {1795603255}
    loss = y*(b-Q)**2+s*b**2+q*(b+h-Y[0]-Q)**2
    G, d, _ = core(v, t, A)
    g, lam, H = t+2*A-d[2]-d[3], t+2*A-d[4]-d[5], F(d[0]-d[5], 2)
    assert (g, lam, H) == (7703293, 27275393, 9497620)
    x = v[0]
    assert 0 < g < min(v[2:4]) and 0 < H < lam < v[4] and x+lam < v[5]
    drop = 2*H*x*(t+2*A-d[0]-d[4])+x*H**2+H*x**2
    limit = G+(g**3+lam**3)/3+H*x*(2*lam+x-H)-drop
    assert limit == G+(g**3+lam**3)/3+2*x*H**2
    assert abs(limit/A**3-F('0.00823')) < F('0.000005') and limit/A**3 < F('0.0083')
    assert abs(h/A-F('2.683')) < F('0.0005')
    assert 3*(limit-loss)/N**3 == DELTA5
    # Independently sum refined degree squares for the same midpoint
    # approximations as in Section 3, using the row heights for columns.
    for n in (1, 3, 6):
        def widths(side):
            return [2*side/(2*n+1)]*n
        def gain(lengths, intercept, jump):
            rows, pos = [], 0
            for i, width in enumerate(lengths):
                height = intercept+(x if i < jump else 0)-pos-width/2
                rows.append((width, height))
                pos += width
            assert all(r > 0 for _, r in rows)
            row = sum(w*r*(2*(intercept+(x if i < jump else 0))-r)
                      for i, (w, r) in enumerate(rows))
            col = sum(w*v*min(r, s) for w, r in rows for v, s in rows)
            return row-col
        finite = G-drop+gain(widths(g), g, 0)+gain([H/n]*n+widths(lam-H), lam, n)
        assert limit-finite == (g**3+(lam-H)**3)/(3*(2*n+1)**2)+H**3/(12*n*n)
    print("K5 limiting profile", DELTA5)


def five_certificates():
    profiles5()
    seed = (RED, OMIT, DOUBLE)
    assert set(OMITTED_PAIRS) == {str(i)+str(j) for i, j in cwr(range(6), 2) if OMIT[i][j] == '1'}
    cycle5 = (0, 4, 2, 1, 5, 3)
    blue = {tuple(sorted((a, b))) for a, b in zip(cycle5, cycle5[1:]+cycle5[:1])}
    blue.update({(3, 3), (5, 5)})
    assert blue == {(i, j) for i, j in cwr(range(6), 2) if RED[i][j] == '0'}
    refined = stairs5()[0][0]
    parent = [i for i, k in enumerate((1, 1, 19, 19, 37, 37)) for _ in range(k)]
    assert set(STAIR_PAIRS) == {str(a)+str(b) for i, a in enumerate(parent)
                                for j, b in enumerate(parent) if a < b and refined[i][j] != RED[a][b]}
    w = [1, 1, 2, 1, 2, 1]
    assert all(sum(x for x, c in zip(w, r) if c == '0') == 3 for r in RED)
    assert sum(w[i]*w[j] for i, j in product(range(6), repeat=2)
               if OMIT[i][j] == '1') == 14 < 3*(8-3)
    assert count5(seed, *SMALL) == 260929
    assert count5(seed, *DENSE) == 432735
    for data, N in ((stairs5(), 784423715796), (unit5(False), 143693), (unit5(True), 143963)):
        assert count5(*data, matched=True) == N


# Section 3. Six-vertex tests and independent counts of the two staircases.
R, K, D = RED, OMIT, sorted(DOUBLE)


def pair(a, b):
    return ''.join(sorted((a, b)))


class Graph:
    def __init__(self, v, r, k, d, t, p, b, u, y, j, m):
        self.v, self.r, self.k, self.d = v, r, k, d
        self.Z = set()
        self.add = set()
        self.t, self.p, self.b, self.u, self.y, self.f = t, p, b, u, y, F(j, m)
        self.q = q = p+b
        self.a = a = y+t+p+2*u
        self.s = s = a-sum(v)-q
        self.w = {**dict(enumerate(v)), 'T': t, 'S': s, 'P': p, 'Y': y, 'Q': q,
                  'B': a+2*u, 'D': a, 'E': a}
        self.tag = {i: 'X' if isinstance(i, int) else i for i in self.w}
        self.slot = {i: 'A' if h in 'XQS' else 'C' if h in 'YTP' else h for i, h in self.tag.items()}
        assert min(self.w.values()) > 0 and sum(self.w.values()) == 5*a and 0 < self.f < 1
        n = len(v)
        for mat in [r, k]:
            assert len(mat) == n and all(len(row) == n and set(row) <= set('01') for row in mat)
            assert all(mat[i][j] == mat[j][i] for i, j in cwr(range(n), 2))
        assert set(d) <= set(range(n)) and len(set(d)) == len(d)
        assert all(r[i][j] == '0' or k[i][j] == '1' for i, j in cwr(d, 2))

    def edge(self, t, bits):
        def red(i, j):
            a, b = t[i], t[j]
            h = pair(self.tag[a], self.tag[b])
            if h == 'XX':
                return self.r[a][b] == '1'
            if h == 'QY':
                return not bits[i, j]
            return h in ('QX', 'SX', 'QQ', 'SS', 'YY', 'TY', 'PX', 'PQ', 'PS')
        slots = tuple(self.slot[a] for a in t)
        if any(a in 'BDE' for a in slots):
            if len(set(slots)) == 1:
                return False
            for i, j in comb(range(3), 2):
                a = slots[i]
                if a != slots[j]:
                    continue
                if (t[i], t[j]) in self.Z:
                    return slots[3-i-j] not in 'DE'
                dest = {'B': 'C', 'D': 'E', 'E': 'A'}.get(a)
                if dest is None:
                    dest = 'D' if (a == 'A') == red(i, j) else 'B'
                if dest == slots[3-i-j]:
                    return False
            return True
        if t in self.add or (t[:2] in self.Z and t[2] == 'Y'):
            return True
        if 'T' in t and 'P' not in t:
            other = [a for a in t if a != 'T']
            if not other:
                return False
            if len(other) == 1:
                return other[0] == 'Y' or other[0] in self.d
            a, b = other
            h = pair(self.tag[a], self.tag[b])
            if h == 'XX':
                return self.k[a][b] == '0'
            return h not in ('YY', 'QS')
        return len({red(i, j) for i, j in comb(range(3), 2)}) == 2

    def triples(self):
        # Clear mass denominators once. Two bit trials suffice per triple.
        scale = lcm(*(w.denominator for w in self.w.values()))
        weights = {k: int(w*scale) for k, w in self.w.items()}
        j, m = self.f.numerator, self.f.denominator
        good = total = 0
        possible = set()
        for t in cwr(self.w, 3):
            keys = [(i, j) for i, j in comb(range(3), 2) if pair(
                self.tag[t[i]], self.tag[t[j]]) == 'QY']
            assert len(keys) <= 2
            mass = prod(weights[a] for a in t)*(1, 3, 6)[len(set(t))-1]
            for seq in product(range(2), repeat=len(keys)):
                # At most two cross pairs, with independent bits conditional on their common endpoint.
                w = mass*j**sum(seq)*(m-j)**(len(keys)-sum(seq))*m**(2-len(keys))
                total += w
                if self.edge(t, dict(zip(keys, seq))):
                    good += w
                    possible.add(t)
        assert total == (5*scale*self.a)**3*m**2
        return F(good, total)-F(21, 25), possible

    def formula(self):
        v, r, k, d = self.v, self.r, self.k, self.d
        t, p, b, u, y, q = self.t, self.p, self.b, self.u, self.y, self.q
        blue = [sum(x for x, c in zip(v, row) if c == '0') for row in r]
        profit = t*sum(x*e for x, e in zip(v, blue))-t * \
            sum(v[i]*v[j] for i, row in enumerate(k) for j, c in enumerate(row) if c == '1')
        profit += t*t*sum(v[i] for i in d)
        loss = t*(t+p)**2+sum(x*(p-e)**2 for x, e in zip(v, blue))
        loss += y*(b-q*self.f)**2+self.s*b*b+q*(q+sum(v)-t-y*self.f-2*u)**2+4*p*u*u
        zw = sum((2 if i != j else 1)*v[i]*v[j] for i, j in self.Z)
        I3 = sum((2 if i < j < h else 1)*v[i]*v[j]*v[h] for i, j, h in self.add)
        return 3*(profit-loss+I3-(p+t)*zw)/(5*self.a)**3

    def check(self):
        delta, possible = self.triples()
        assert delta == self.formula(), (delta, self.formula())
        assert delta > 0
        # Each branch rejected on a missing triple counts every nondecreasing
        # completion, by stars and bars. Surviving assignments share each YQ bit.
        labels = list(self.w)

        def visit(t, start):
            remaining = 6-len(t)
            if remaining == 0:
                keys = [(i, j) for i, j in comb(range(6), 2) if pair(
                    self.tag[t[i]], self.tag[t[j]]) == 'QY']
                for seq in product(range(2), repeat=len(keys)):
                    bits = dict(zip(keys, seq))
                    for a in comb(range(6), 3):
                        local = {(i, j): bits.get((a[i], a[j])) for i, j in comb(range(3), 2)}
                        if not self.edge(tuple(t[i] for i in a), local):
                            break
                    else:
                        raise AssertionError(('K6', t, bits))
                return 1
            count = 0
            for i in range(start, len(labels)):
                x = labels[i]
                if all((a, b, x) in possible for a, b in comb(t, 2)):
                    count += visit(t+(x,), i)
                else:
                    count += choose(len(labels)-i+remaining-2, remaining-1)
            return count
        count = visit((), 0)
        assert len(self.w)+5 == (61 if self.Z else 55)
        assert count == choose(len(self.w)+5, 6)
        assert count == (55525372 if self.Z else 28989675)
        print('covered', count, 'six-multisets', flush=True)
        return delta


# (six masses, special E width, p,b,u,y) scaled by 10^10
LIFT = (21500734176, 19534362648, 46501733976, 26565007904, 48468105504, 26998611680,
        967565588, 66880778551, 111821248, 55965589, 73723681804987)
DIRECT = (21460365631, 19368889657, 46229375525, 26541269532, 48320851501, 26762592750,
          1094684547, 66568998845, 111606424, 55858242, 73164198770112)


def stairs(data, direct, n=3):
    *w, h, p, b, u, y = [F(x, 10**10) for x in data]
    d = [sum(v for v, c in zip(w, row) if c == '0') for row in R[:6]]
    g = 1+2*p-d[2]-d[3]
    lam = 1+2*p-d[4]-d[5]
    l = 1+p-d[1] if direct else F(0)
    assert 0 < h < lam < w[4] and w[0]+lam < w[5] and 0 < g < min(w[2:4]) and 0 <= l < w[1]
    # Each record is (base class, strip index, strip weight).
    rec = [(0, 0, w[0])]
    for i, side in [(1, l), (2, g), (3, g)]:
        width = 2*side/(2*n+1)
        if width:
            rec.extend((i, j, width) for j in range(n))
        rec.append((i, n, w[i]-n*width))
    heights = []
    x = F(0)
    for j in range(2*n):
        width = h/n if j < n else 2*(lam-h)/(2*n+1)
        rec.append((4, j, width))
        heights.append(lam+(w[0] if j < n else 0)-x-width/2)
        x += width
    rec.append((4, 2*n, w[4]-x))
    heights.append(0)
    for j in range(2*n+1):
        rec.append((5, j, (heights[j-1] if j else w[5])-heights[j]))
    v = [a[2] for a in rec]
    assert all(sum(x for a, j, x in rec if a == i) == w[i] for i in range(6))

    def selected(i, j):
        a, s, _ = rec[i]
        c, t, _ = rec[j]
        return a == c == 1 and s+t < n

    def color(i, j):
        (a, s, _), (c, t, _) = sorted([rec[i], rec[j]])
        if (a, c) == (0, 4):
            return str(int(t < n))
        if (a, c) == (2, 3):
            return str(int(s+t >= n))
        if (a, c) == (4, 5):
            return str(int(t <= s))
        if selected(i, j):
            return '0'
        return R[a][c]
    r = [''.join(color(i, j) for j in range(len(v))) for i in range(len(v))]
    k = [''.join('0' if selected(i, j) else K[a][c] for j, (c, _, _) in enumerate(rec))
         for i, (a, _, _) in enumerate(rec)]
    dt = [i for i, (a, _, _) in enumerate(rec) if a in D]
    f = (p+2*b+sum(w)-1-2*u)/(y+p+b)
    G = Graph(v, r, k, dt, 1, p, b, u, y, f.numerator, f.denominator)
    G.Z = {(i, j) for i, j in cwr(range(len(v)), 2) if selected(i, j)}
    G.add = {t for t in cwr(range(len(v)), 3) if all(r[i][j] == '0' for i, j in comb(t, 2))
             and 0 < sum(ij in G.Z for ij in comb(t, 2)) < 3}
    G.gaps = (g, lam-h, l, h)
    G.rec = rec
    return G


def test_repair(graph):
    g = graph
    # The selected-loop class together with block 2 witnesses an added
    # monochromatic blue edge. Q and S extend it to a five-clique in A.
    i = next(i for i, j in sorted(g.Z) if i == j)
    k = next(j for j, (a, _, _) in enumerate(g.rec) if a == 2)
    assert (i, i, k) in g.add
    assert {''.join(str(g.rec[j][0]) for j in t) for t in g.add} == {'112', '115'}
    assert all(g.edge(t, {}) for t in comb((i, i, k, 'S', 'Q'), 3))
    # A five-clique entirely in X, using the first CD incidence.
    j = next(j for j, (a, _, _) in enumerate(g.rec) if a == 3)
    assert all(g.edge(t, {}) for t in comb((0, i, i, k, j), 3))
    # An E-only rule would add back both D triples on this pair.
    bad = (i, i, 'B', 'B', 'D', 'D')
    assert [t for t in comb(bad, 3) if not g.edge(t, {})] == [(i, i, 'D')]*2
    zw = sum((1+(i != j))*g.v[i]*g.v[j] for i, j in g.Z)
    I3 = sum((2 if i < j < k else 1)*g.v[i]*g.v[j]*g.v[k] for i, j, k in g.add)
    h = sum(v for v, (a, _, _) in zip(g.v, g.rec) if a in (2, 5))
    assert I3 == zw*h and h > g.p
    assert (h-g.p-1)*zw < 0   # counting the exterior change alone is insufficient
    assert I3-g.p*zw > F('0.04084')


def threshold_check():
    # Sort up to six vertices by decreasing distance from the midpoint,
    # breaking equal distances in favor of the nonnegative side. The sign
    # of the earlier vertex then decides the strict threshold comparison.
    # Every such binary word embeds into the seven labels for n=6.
    for signs in product(range(2), repeat=6):
        order = [6, 0, 5, 1, 4, 2, 3]
        index = 0
        labels = []
        for negative in signs:
            if (order[index] < 3) != negative:
                index += 1
            labels.append(order[index])
        assert all((labels[i]+labels[j] < 6) == signs[i] for i, j in comb(range(6), 2))
    for rows in range(7):
        for cut in range(rows+1):
            assert [i for i in range(rows) if i+(6-cut) < 6] == list(range(cut))
            for first in range(rows+1):
                labels = list(range(first))+list(range(6, 6+rows-first))
                col = labels[cut-1]+1 if cut else 0
                assert 0 <= col <= 12
                assert [i for i, r in enumerate(labels) if col > r] == list(range(cut))


def profile(data, direct):
    # A second evaluation of the limiting bracket, from the six base blocks.
    *w, h, p, b, u, y = [F(x, 10**10) for x in data]
    d = [sum(v for v, c in zip(w, row) if c == '0') for row in R[:6]]
    f = (p+2*b+sum(w)-1-2*u)/(y+p+b)
    base = Graph(w, [r[:6] for r in R[:6]], [r[:6] for r in K[:6]], D,
                 1, p, b, u, y, f.numerator, f.denominator)
    gap = 1+2*p-d[2]-d[3]
    lam = 1+2*p-d[4]-d[5]
    x = w[0]
    correction = -2*h*x*(1+2*p-d[0]-d[4])-x*h*h-h*x*x
    gain = gap**3/3+correction+lam**3/3+h*x*(2*lam+x-h)
    if direct:
        gain += (1+p-d[1])**3/6
    return base.formula()+3*gain/(5*base.a)**3


def limit(data, direct):
    for n in (1, 3, 6):
        g = stairs(data, direct, n)
        if n == 6:
            delta = g.check()
            if direct:
                test_repair(g)
        else:
            delta, _ = g.triples()
            assert delta == g.formula()
        left, right, z, h = g.gaps
        tail = (left**3/3+right**3/3+z**3/6)/(2*n+1)**2+h**3/(12*n*n)
        bound = delta+3*tail/(5*g.a)**3
        if n == 1:
            answer = profile(data, direct)
        assert bound == answer
    print('K6 limit', answer)
    return answer


def link_checks():
    # Finite implications used. An endpoint may be replaced,
    # or its predecessor doubled when this endpoint is deleted.
    V = set(range(5))
    pairs = list(comb(range(5), 2))

    def admissible(t):
        return all(m <= 2 and (m == 1 or (i+1) % 5 not in t) for i, m in Counter(t).items())
    for bits in product(range(2), repeat=10):
        H = [set(e) for e, b in zip(pairs, bits) if b]
        m = len(H)
        if m == 1:
            ends = H[0]
            forced = set()
            for i in ends:
                rest = V-{i}
                for new in (i, (i-1) % 5):
                    assert admissible(list(rest)+[new]) and all(not e <= rest for e in H)
                    forced.add(new)
            if len(forced) < 4:
                i, = [x for x in ends if (x+1) % 5 in ends]
                assert V-forced == {(i-2) % 5, (i-3) % 5}
                for row in product(range(2), repeat=5):
                    hits = {j for j, b in enumerate(row) if b}
                    if len(hits) > 1 or not hits-{i} or not hits-{(i+1) % 5}:
                        continue
                    if hits & {(i+1) % 5, (i-1) % 5}:
                        assert hits == {(i-1) % 5}
                j = (i-2) % 5
                assert j == ((i-1)-1) % 5 and j == ((i-4)-3) % 5
                assert i not in [(i-r) % 5 for r in (1, 2, 3)]
        if any(all(i in e for e in H) for i in V):
            continue
        assert m >= 2
        if m == 2:
            a, b = H
            assert a.isdisjoint(b)
            for j in a | b:
                assert sum(j not in e for e in H) == 1
            h, = V-(a | b)
            q = (h+1) % 5
            other = b if q in a else a
            for x in other:
                rest = V-{q, x}
                assert admissible(list(rest)+[h]) and all(not e <= rest for e in H)
        else:
            assert max(sum(i in e for e in H) for i in V) <= m-1
            for d in (F(21, 5), 5):
                assert 2*m-(5-d)*(m-1) >= 2*d-4 > d
    assert 5**3-5*(1+3) == 105
    assert len(pairs) == 10 and 2**len(pairs) == 1024
    for d, bound in ((F(21, 5), F(2, 35)), (F(5), F(3, 7))):
        assert d-4-(d/2-F(17, 10))**2/F(28, 25) == bound > 0
    print('five-slot link checks: 1024 missing graphs and all local replacements')


# Section 4. Sign matrices, concentration and the integer threshold.
def det(matrix):
    """Fraction-free elimination."""
    a = [list(row) for row in matrix]
    n = len(a)
    sign = prev = 1
    for i in range(n-1):
        if not a[i][i]:
            for j in range(i+1, n):
                if a[j][i]:
                    a[i], a[j] = a[j], a[i]
                    sign = -sign
                    break
            else:
                return 0
        p = a[i][i]
        for j in range(i+1, n):
            for k in range(i+1, n):
                a[j][k], rem = divmod(p*a[j][k]-a[j][i]*a[i][k], prev)
                assert not rem
        prev = p
    return sign*a[-1][-1]


def partitions(n, total, budget, lo=1):
    if not n:
        if not total:
            yield ()
        return
    for i in range(lo, total//n+1):
        if n*i*i > budget:
            break
        if (total-i)**2 <= (n-1)*(budget-i*i):
            for tail in partitions(n-1, total-i, budget-i*i, i):
                yield (i,)+tail


def rank(rows):
    basis = {}
    for row in rows:
        v = list(row)
        for i, u in basis.items():
            if v[i]:
                v = [u[i]*x-v[i]*y for x, y in zip(v, u)]
        if any(v):
            basis[next(i for i, x in enumerate(v) if x)] = v
    return len(basis)


def small_support():
    for s in range(1, 8):
        assert s**s <= 18**2*4**(s-1)
    assert 8**8 == 32**2*4**7 and 32 <= 2*18
    assert 8**7 == 512*4**6 and 8*512 == 64**2
    # Cofactors, divided by 64, are positive after a common sign choice.
    # One representative of each antipodal pair of zero sign rows suffices.
    count = candidates = 0
    signs = [(1,)+p for p in product((1, -1), repeat=7)]
    for total in range(38, 65, 2):
        for w in partitions(8, total, 512):
            count += 1
            # Fix the first sign positive. Each subset lists negative signs.
            sums = [0]
            for a in w[:0:-1]:
                sums += [x+a for x in sums]
            half = total//2
            if half-1 not in sums and half+1 not in sums:
                continue
            if sums.count(half) < 7:
                continue
            candidates += 1
            zero = [row for row, t in zip(signs, sums) if t == half]
            assert all(sum(x*y for x, y in zip(row, w)) == 0 for row in zero)
            assert rank(zero) < 7, w
    assert (count, candidates) == (48834, 8323)
    print('order 8 partitions', count, 'rank tests', candidates)


def block_bound(m):
    return 1 if not m else (8+2*m)*8**(m-1)


def large_blocks(m, other):
    """All possible (det U, det(U-yy^T)) for near-maximal parity blocks U."""
    pairs = list(comb(range(1, m), 2))
    a = [[10 if i == j else 2 for j in range(m)] for i in range(m)]
    out = set()
    for bits in product((-2, 2), repeat=len(pairs)):
        for (i, j), b in zip(pairs, bits):
            a[i][j] = a[j][i] = b
        d = det(a)
        if d*block_bound(other) <= 7741*4**8:
            continue
        for tail in product((-1, 1), repeat=m-1):
            v = (1,)+tail
            minor = det([[x-v[i]*v[j] for j, x in enumerate(row)]
                         for i, row in enumerate(a)])
            out.add((d, minor))
    return out


def large_support():
    for p in range(5):
        upper = F(block_bound(p)*block_bound(9-p), 4**8)
        assert upper <= 9216
        if p <= 1:
            assert upper < 7742
            continue
        for m in (p, 9-p):
            assert 64*block_bound(m-2)*block_bound(9-m) < 7742*4**8
        left, right = large_blocks(p, 9-p), large_blocks(9-p, p)
        comparisons = 0
        for d, a in left:
            for e, b in right:
                if d*e >= 7742*4**8:
                    comparisons += 1
                    assert a*e+b*d-d*e != 4**8, (p, d, a, e, b)
        assert comparisons == {2: 8, 3: 44, 4: 111}[p]
    assert 1-F(4**2, 10**2) == F('0.84')
    assert 9216*F(84, 100) < 7742
    for k in range(10):
        assert k*9215 < (290-18*(9-k))**2
        assert k*7740 < (270-18*(9-k))**2
        assert k*2303 <= (269-18*(9-k))**2
    print('order 9 Gram checks passed')


def analytic_rank():
    # No determinant search. Check the projection and parity bounds.
    assert F(1, 21) < F(1, 18) and 32 < 2*21
    threshold = F(22**2*128**2, 8**8)
    assert F(128**2, 8**8) == F(1, 1024) and threshold == F(121, 256)
    assert 1-F(3, 4)**2 == F(7, 16) < threshold
    assert max((1-F(s, 16))**(8-s) for s in range(2, 7)) == F(7, 8)**6 < threshold
    pair = 1-F(1, 2)**2
    assert pair == F(3, 4) and 1-F(1, 4)**2 == F(15, 16)
    assert max(pair**2*F(15, 16)**4, pair**3) < threshold
    assert (1-F(3, 16))*pair**2 == F(117, 256) < threshold
    assert 2**6*2 == 128 and 8*2**6 == 4*128
    assert max(F(block_bound(s)*block_bound(9-s), 4**8) for s in range(10)) == 9216
    assert 21*9 == 189 and 84 == 4*21 and 42**2 == 21*84
    assert 298 < 189+F(9215, 84) < 299
    assert 9216//4-1 == 2303 and 189+F(2303, 84) < 217
    assert 298+2 == 300 and 300*H0 == F(249, 25)
    h = F(8, 3)
    for B in (0, cap):
        x, y = B**2*(h-B), (2-B)**2*(h+B-F('0.12'))
        if B:
            assert (x, y) == (F(214149, 125000), F(256907, 75000))
            assert 4*x*y > (F(249, 25)-x-y)**2
        else:
            assert y == 4*(h-2*radius) > F(249, 25)
    print("Analytic sign bound 298 at h/A >= 8/3 passed.")


def determinant_arithmetic():
    # Schur complement induction on a parity class. Also rederive order-ten 144.
    for m in range(2, 11):
        assert 64*block_bound(m-2) <= block_bound(m)
        assert (10-F(4*(m-1), 10+2*(m-2)))*block_bound(m-1) == block_bound(m)
    assert max(block_bound(p)*block_bound(10-p) for p in range(11)) == (144*512)**2

    # A sharp support-eight example, one representative per antipodal pair.
    w = tuple(range(1, 9))
    rows = [(1,)+p for p in product((-1, 1), repeat=7)]
    vals = [sum(x*y for x, y in zip(row, w)) for row in rows]
    assert rank(row for row, t in zip(rows, vals) if t == 0) == 7
    assert F(min(abs(t) for t in vals if t), sum(w)) == F(1, 18)


def compare_radicals(u, v, m):
    """Compare sqrt(u)+sqrt(v) to m for nonnegative u,v,m."""
    assert min(u, v, m) >= 0
    d = m*m-u-v
    if d < 0:
        return 1
    return (4*u*v > d*d)-(4*u*v < d*d)


H0 = F('0.0332')
h0 = F('2.68')
cap = F('1.02')
radius = F('0.06')


def preliminary():
    assert H0 == 4*F('0.0083')
    assert 1+radius == F('1.06') and cap-1 == F('0.02')
    assert F('3.16')**2/H0-2 > 298 and F('3.16')**2/H0-2 < 299
    assert 269+2 == 271 and 271*H0 < 3**2
    assert 292*H0 < F('3.16')**2
    for h, L, target in ((h0, 53, F('3.16')), (F('2.44'), 21, F(3))):
        assert (2*h-4)**2 > (L+2)*H0
        assert 4*L*(cap-1)**2 > H0
        assert radius-(cap-1) == 2*radius/3
        # 4x^2(h-11x/8), increasing up to 1.
        assert 1+F(3, 8) == F(11, 8)
        assert 2*h > 3*F(11, 8)
        assert 4*radius**2*(h-F(11, 8)*radius) > H0
        assert h-cap > 1 and h-2*radius > 1
        for B in (0, cap):
            q = 2-B
            assert B*(h-B)+q*(h+B-2*radius) >= 2*h-F('0.24')
            u, v = B*B*(h-B), q*q*(h+B-2*radius)
            assert compare_radicals(u, v, target) == 1
            if h == h0 and B:
                assert compare_radicals(u, v, F('3.16842508')) == 1
                assert compare_radicals(u, v, F('3.16842509')) == -1
                assert compare_radicals(u, v, F('3.2')) == -1
    h = F('2.678')
    assert 4*(2*h-F('0.24')) > H0
    assert ((2*h-F('0.24'))**2/H0-2-h)/2 > 390
    # A coarser bound before centering.
    g = H0/4
    a = (h0-2*radius)**2
    opt = 4*a/(3*g)
    assert 3*(g*opt-a)/opt**4 == F(81, 256)*g**4/a**3 < F(534, 10**14)
    print('Concentration and radical comparisons passed.')


def centered():
    # At most one Q can exceed .55.
    lo = F('2.678')
    p = F('0.55')
    assert 2*(2*p-1) == F('0.2')
    assert H0 < p*F('0.25')**2
    assert (2*(2*p-1))**2*(lo-F('0.25')) > H0
    for q in (F('1.75'), F(2)):
        assert cap**2+p*(q-cap) <= 2*(q-1)
    # For B >= .25, -0.02 <= u=1-B <= .75.
    lm = F('0.007')
    dm = 2*radius
    wm = lm+2*(cap-1)
    coeff = F('1.004')
    assert 1+lm/2 <= coeff
    assert 2*F('0.75')*(1-F('0.75')) >= F('1.75')*(lm+wm+dm)
    # Substitution at u=(lambda-w)/2. Verify the degree-two identity by
    # interpolation in each variable, including formal values outside the box.
    for l, w, d in product(map(F, range(3)), repeat=3):
        u = (l-w)/2
        assert 2*u*(1-u)-(1+u)*(l+w+d) == -2*w-l*l+l*w-(1+u)*d
    assert lo-radius-lm/2-dm/8 >= F('2.59')
    # Degree at most 4 in each variable after clearing denominators.
    # Verify both square completions and the bound for C by interpolation.
    for z, l, h, e in product(map(F, range(5)), repeat=4):
        q = h+1
        assert (4*z*z*(h-z-e/2)+q*e*e ==
                4*z*z*(h-z)-z**4/q+q*(e-z*z/q)**2)
        assert (z*z*(h-z-e/2)+q*(e-l)**2 ==
                z*z*(h-z-l/2)-z**4/(16*q)+q*(e-l-z*z/(4*q))**2)
        assert (1+z)**2-(1-z)**2-2*(1+z)*(z+e) == 2*z*(1-z)-2*(1+z)*e
        assert (e-l)**2 == e*e-2*l*e+l*l
        for a, b in ((390, F(2)), (F('2.59'), coeff)):
            assert a*z*z-2*b*l*z == a*(z-b*l/a)**2-(b*l)**2/a
    assert 2*lm + F(4, 390) + coeff**2/F('2.59') < F('0.42')
    assert 390 >= 2 and F('2.59') >= coeff   # positive odd-lattice deviations >= 2 lambda
    add = h0-F('0.42')
    assert add == F('2.26')
    l = F('0.004645')
    beta = 4*l*h0+add*l*l-H0
    assert 0 < l < lm and beta > 0
    assert (wm, dm) == (F('0.047'), F('0.12'))
    optimum = 3*beta/(2*l*l)
    upper = F(3, 4)*(optimum*l*l-beta)/optimum**3
    assert upper == l**6/(9*beta**2) == F(642827257939177921, 159549025104117261891216000000)
    assert upper == CEILING
    # Global maxima certified by factoring the gaps after multiplying by N^3 or N^4.
    g, a = H0/4, (h0-2*radius)**2
    opt = 4*a/(3*g)
    for k in map(F, range(5)):
        x = k*optimum
        assert upper*x**3-F(3, 4)*(l*l*x-beta) == F(3, 8)*beta*(k-1)**2*(k+2)
        x = k*opt
        assert F(81, 256)*g**4/a**3*x**4-3*(g*x-a) == a*(k-1)**2*(k*k+2*k+3)
    print('Centered ceiling', upper)
    slope = H0/(2*h0)
    floor = 2*h0*2/slope-H0/slope**2+add
    assert 0 < slope < lm and floor == (2*h0)**2/H0+add > F('867.6')
    # Integer lower bound. A is integral for even N and half-odd-integral otherwise.
    slope = H0/(2*lo)
    floor = 4*lo/slope-H0/slope**2+lo-F('0.42')
    assert 0 < slope < lm and floor > 866
    c = 2*lo-F('0.24')
    assert 2*c == F('10.232') and c == F('5.116')
    assert slope == F('0.0332')/F('5.356')
    assert 2*lo == F('5.356') and lo-F('0.42') == F('2.258')
    assert 2*c/H0 == F('10.232')/F('0.0332')
    assert c/H0 > 154 and 2*c/H0*866 > 141375
    assert 1/F('154.5') < lm
    assert F('166.5')*866 > 141375
    possible, bounds = [], []
    for m in range(155, 167):
        A = F(2*m-1, 2)
        h = -((-lo*A)//1)
        assert h-1 < lo*A <= h
        if 2*h*A-1 >= H0*A**3:
            continue
        possible.append(m)
        # N0 = A(L+q) + h + 2t in original units. Here t >= 1.
        lower = 4*h*A-2-H0*A**3+h+2
        bounds.append((lower, A, h))
        assert lower > 141374
    assert possible == [163, 164, 165, 166]
    assert [F(2*m-1, 2) for m in possible] == list(map(F, ['162.5', '163.5', '164.5', '165.5']))
    assert min(bounds) == (F('141374.28125'), F('162.5'), 436)
    assert min(bounds)[0]//1+1 == 141375
    print('integer N >= 141375, minimum strict threshold', min(bounds)[0])


# Sections 5 and 6. Alternating bijections, links and whole-slot omissions.
pop = getattr(int, 'bit_count', lambda x: bin(x).count('1'))
V = range(6)
cycle = (0, 3, 1, 4, 2, 5)
succ = (3, 4, 5, 1, 2, 0)


def old(t, s=succ):
    """Old edge on a multiset, sides listed consecutively."""
    k = len(s)//2
    a, b, c = sorted(t)
    if a == c:
        return False
    if a//k == c//k:
        return a == b or b == c
    if a == b:
        return s[a] == c
    if b == c:
        return s[c] == a
    return True


def clique(t, s=succ):
    return all(old(u, s) for u in comb(t, 3))


def bits(x):
    while x:
        b = x & -x
        yield b
        x -= b


def hitting(clauses, costs, budget):
    """All covers of cost <= budget, stopping once covered (report slack).
    A disjoint or capacitated packing of clauses supplies a lower bound."""
    def visit(C, banned, left, used):
        if not C:
            yield used, left
            return
        capacity = {}
        lb = 0
        first = None
        width = 100
        for c in C:
            available = c & ~banned
            if not available:
                return
            size = pop(available)
            if size < width:
                width = size
                first = available
            z = min(capacity.get(i, costs[i]) for i in bits(available))
            if z:
                lb += z
                if lb > left:
                    return
                for i in bits(available):
                    capacity[i] = capacity.get(i, costs[i])-z
        for b in bits(first):
            if costs[b] <= left:
                yield from visit([c for c in C if not c & b], banned, left-costs[b], used | b)
            banned |= b
    yield from visit(sorted(set(clauses), key=lambda c: (pop(c), c)), 0, budget, 0)


def cover_instance(labels, repeated, double=()):
    # Minimum omitted pair mass to hit every old 4-clique and every
    # old triple inside the prescribed double-neighbor set.
    tuples = cwr if repeated else comb
    U = range(len(labels))
    index = {p: 1 << i for i, p in enumerate(tuples(U, 2))}

    def cl(t):
        return clique(tuple(labels[i] for i in t))
    costs = {b: (2 if labels[i] == labels[j] else 1) if not repeated
             else (1 if i == j else 2) for (i, j), b in index.items()}
    constraints = [sum(index[p] for p in set(comb(t, 2)))
                   for r, A in ((4, U), (3, sorted(double))) for t in tuples(A, r) if cl(t)]
    return index, costs, constraints


def double_checks():
    # Coarse links, including all choices of double neighbors of size 5 or 6.
    result = []
    for d, lower in ((0, 9), (5, 13), (6, 18)):
        for D in comb(V, d):
            index, w, C = cover_instance(V, True, D)
            covers = list(hitting(C, w, lower))
            assert covers and all(slack == 0 for m, slack in covers)
            result.append((d, len(covers)))
    assert result[0] == (0, 8)
    print('Coarse minimum K for unrestricted / 5 / 6 double neighbors: 9, 13, 18')
    for D in comb(V, 4):
        _, w, C = cover_instance(V, True, D)
        assert not any(hitting(C, w, 9))
    # The stronger subdivided bound uses only these small triangle cases.
    labels = [i//2 for i in range(12)]
    tests = 0
    checked = set()
    for d, lower in ((10, 19), (11, 20), (12, 23)):
        for D in comb(range(12), d):
            # Classify all 79 choices. Swapping the two samples at a label
            # and rotating the directed cycle preserve weights and clauses.
            tests += 1
            n = tuple(sum(labels[i] == a for i in D) for a in cycle)
            key = min(n[r:]+n[:r] for r in range(6))
            if key in checked:
                continue
            checked.add(key)
            index, w, C = cover_instance(labels, False, D)
            assert not any(hitting(C, w, lower-1))
        assert F(lower, 2) >= 9+F((d-9)**2, 4)
    assert tests == 79 and len(checked) == 6
    print('Two representatives per label, double-neighbor tests:', tests)


def sides():
    """All feasible induced graphs on one sampled side up to the 3 independent swaps."""
    P = list(comb(V, 2))
    I = {p: 1 << i for i, p in enumerate(P)}

    def mask(t):
        return sum(I[p] for p in comb(sorted(t), 2))
    forb = [mask((2*a, 2*a+1, 2*b, 2*b+1)) for a, b in comb(range(3), 2)]
    off = [p for p in P if p[0]//2 != p[1]//2]
    diag = sum(I[p] for p in P if p not in off)
    match = [(r, sum(I[p] for p in J)) for r in (3, 2, 1, 0) for J in comb(off, r)
             if len(set(sum(J, ()))) == 2*r]
    covers = [(r, sum(I[a, b] for a, b in off if a not in A and b not in A))
              for r in range(7) for A in comb(V, r)]
    triangles = [(t, mask(t), next(i//2 for i, j in comb(t, 2) if i//2 == j//2))
                 for t in comb(V, 3) if len({i//2 for i in t}) == 2]
    gens = [[I[tuple(sorted((i ^ (s >> (i//2) & 1), j ^ (s >> (j//2) & 1))))] for i, j in P]
            for s in range(8)]
    seen = set()
    classes = defaultdict(list)
    for M in range(1 << 15):
        if M in seen or not all(M & f for f in forb):
            continue
        orbit = {sum(b for i, b in enumerate(g) if M >> i & 1) for g in gens}
        seen.update(orbit)
        K = pop(M)+pop(M & diag)
        nu = next(r for r, J in match if not J & M)
        tau = next(r for r, C in covers if C & M == C)
        tri = [(t, k) for t, z, k in triangles if not z & M]
        req = 2*len({k for t, k in tri})
        edges = [p for p in off if not M & I[p]]
        missing = [p for p in P if M & I[p]]
        classes[K, nu, tau, req].append((edges, tri, missing, len(orbit)))
    return classes


def cross_covers(C, limit):
    """Unit-cost version for the 36 cross pairs."""
    def visit(active, ban, left, used):
        if not active:
            yield used, left
            return
        if not left:
            return
        packed = bound = 0
        width = 5
        for c in active:
            y = c & ~ban
            if not y:
                return
            if pop(y) < width:
                width, first = pop(y), y
            if not y & packed:
                packed |= y
                bound += 1
                if bound > left:
                    return
        for b in bits(first):
            yield from visit([c for c in active if not c & b], ban | b, left-1, used | b)
            ban |= b
    yield from visit(C, 0, limit, 0)


def bad_sample():
    # One representative. The 24 images are the 6 rotations and 2 swaps
    # on each of the first two labels around the cycle.
    return {(0, 6), (0, 7), (1, 6), (2, 3), (4, 5), (4, 6), (5, 6),
            (7, 8), (7, 9), (7, 10), (7, 11), (8, 10), (8, 11), (9, 10), (9, 11)}


def flags(index, costs, C, images):
    """Check all completions of the conditioning events, including overlaps."""
    def block(label): return (2*label, 2*label+1)
    def one(i, j): return index[tuple(sorted((i, j)))]
    def between(S, T): return sum(one(i, j) for i in S for j in T)
    count = Counter()
    for start in V:
        A, B, L1, R1, L2, R2 = map(block, cycle[start:]+cycle[:start])
        outside = one(*L1) | one(*L2) | between(R1, R2)
        assert sum(costs[b] for b in bits(outside)) == 8
        free = [one(*A), one(*B)]+[one(i, j) for i in A for j in B]
        for is_c in product((False, True), repeat=2):
            base = outside
            for i, c in zip(B, is_c):
                base |= between([i], L2 if c else R1+R2)
            for decisions in product(range(2), repeat=6):
                missing = base | sum(b for b, v in zip(free, decisions) if v)
                if not all(missing & m for m in C):
                    continue
                count[missing] += 1
                if all(is_c):
                    assert one(*B) & missing
                for i, c in zip(B, is_c):
                    if c:
                        assert all(missing & one(i, j) for j in A)
                    else:
                        assert missing & (one(*A) | between([i], A))
                # Every pair on distinct left labels forms a retained
                # old-edge triangle with every point in R1 or R2.
                for X, Y in comb((A, L1, L2), 2):
                    for i, j, k in product(X, Y, R1+R2):
                        assert old((i//2, j//2, k//2))
                        assert not missing & (one(i, j) | one(i, k) | one(j, k))
    assert images <= count.keys()
    assert all(n == 1 or sum(costs[b] for b in bits(m)) == 18 for m, n in count.items())


def sampled_links():
    index, costs, C = cover_instance([i//2 for i in range(12)], False)
    assert len(C) == 198
    bad = bad_sample()
    mask = sum(index[p] for p in bad)
    assert all(mask & c for c in C) and sum(costs[b] for b in bits(mask)) == 17
    for t in cwr(V, 3):
        assert old(t) == old(tuple(succ[i] for i in t))
    images = set()
    for r, a, b in product(V, range(2), range(2)):
        def perm(i):
            j = i//2
            return 2*cycle[(cycle.index(j)+r) % 6]+((i % 2) ^ (a if j == 0 else b if j == 3 else 0))
        images.add(sum(index[tuple(sorted((perm(i), perm(j))))] for i, j in bad))
    assert len(images) == 24
    flags(index, costs, C, images)
    # Count all such samples independently. Every 4-clique is within one side,
    # a triangle plus a destination or a rectangle with two off-diagonal edges.
    S = sides()
    total = 0
    for (a, nu, tau, p), left in S.items():
        for (b, v, u, q), right in S.items():
            limit = 17-a-b
            if max(nu*u, v*tau, p, q) > limit:
                continue
            for E, T, M, s in left:
                for G, U, N, t in right:
                    clauses = [sum(1 << (6*i+j) for i in tri)
                               for tri, k in T for j in (2*k, 2*k+1)]
                    clauses.extend(sum(1 << (6*i+j) for j in tri)
                                   for tri, k in U for i in (2*((k+1) % 3), 2*((k+1) % 3)+1))
                    clauses.extend(sum(1 << (6*i+j) for i in e for j in g)
                                   for e in E for g in G)
                    for z, slack in cross_covers(clauses, limit):
                        assert slack == 0
                        actual = sum(index[p] for p in M)
                        actual += sum(index[i+6, j+6] for i, j in N)
                        actual += sum(index[i, j+6] for i, j in product(V, V) if z >> (6*i+j) & 1)
                        assert actual in images
                        total += s*t
    assert total == len(images)
    print('All samples below 18:', total, 'in one orbit at 17')


def family():
    cases = list(cwr(V, 5))
    assert len(cases) == 252 and not any(map(clique, cases))
    assert sum(not old(t) for t in product(V, repeat=3)) == 54
    # Check all bijection pairs up to k=4 after relabeling f to identity.
    for k in (2, 3, 4):
        A = range(2*k)
        for perm in permutations(range(k)):
            s = tuple(range(k, 2*k))+perm
            assert all((i < k) != (s[i] < k) for i in A)
            assert not any(clique(t, s) for t in cwr(A, 5))
            assert sum(not old(t, s) for t in product(A, repeat=3)) == 2*k**3
            # Cubic coefficients. 4P - W^3 = 3 W d^2 - 12 d Z + 12 D.
            lhs = Counter()
            rhs = Counter()
            def sign(i): return 1 if i < k else -1
            for i, j, l in product(A, repeat=3):
                t = tuple(sorted((i, j, l)))
                lhs[t] += 4*int(not old(t, s))-1
                rhs[t] += 3*sign(i)*sign(j)-12*sign(i)*sign(j)*(j == l)
            dis = Counter()
            for i, j in enumerate(s):
                for a, c in ((i, 2), (j, 1)):
                    for b, d, v in ((i, i, 1), (i, j, -2), (j, j, 1)):
                        dis[tuple(sorted((a, b, d)))] += c*v
                rhs[i, i, i] += 12
                rhs[tuple(sorted((i, i, j)))] -= 12
            assert all(lhs[t] == rhs[t] for t in cwr(A, 3))
            assert all(dis[t] == sum(3*((t == (i, i, i))-(t == tuple(sorted((i, i, j)))))
                                     for i, j in enumerate(s)) for t in cwr(A, 3))
    # The weighted combination is essential.
    for x, y in ((F(4, 5), F(1, 5)), (F(1, 5), F(4, 5))):
        d1 = x*(x-y)**2+y**3
        d2 = y*(x-y)**2+x**3
        assert min(d1, d2) < (x*x-y*y)**2 <= (2*d1+d2)/3
    # Independently sort both sides, including ties and zeros.
    for a, b in product(cwr(range(4), 3), repeat=2):
        best = sum(x*x*y for x, y in zip(a, b))
        assert all(best >= sum(x*x*y for x, y in zip(a, p)) for p in permutations(b))
        D = sum((x+y)*(x-y)**2 for x, y in zip(a, b))
        Z = sum(x*x-y*y for x, y in zip(a, b))
        assert (sum(a)+sum(b))*D >= Z*Z
    print('Base: 252 five-multisets, density 162/216. Bijections and cubic identities through k=4.')


def edit():
    # Minimize the six diagonal signs separately, with 15 off-diagonal bits.
    P = list(comb(V, 2))
    idx = {tuple(sorted((i, j))): a for a, (i, j) in enumerate(P)}
    def pair(i, j): return idx[tuple(sorted((i, j)))]
    stars = [[pair(i, j) for j in V if j != i] for i in V]
    tables = []
    for i in V:
        def score(row):
            return sum((2*old((i, j, k))-1)*row[j]*row[k] for j, k in product(V, repeat=2))
        tables.append({v: min(score(v[:i]+(x,)+v[i:]) for x in (-1, 1))
                       for v in product((-1, 1), repeat=5)})
    best = 0
    mins = {}
    for z in product((-1, 1), repeat=15):
        Q = sum(table[tuple(z[e] for e in star)] for table, star in zip(tables, stars))
        best = min(best, Q)
        h = [sum(z[pair(i, j)] == 1 for i, j in comb(side, 2)) for side in (range(3), range(3, 6))]
        n = 2*sum(v in (1, 2) for v in h)
        b = [z[pair(i, succ[i])] for i in cycle]
        for sign in (-1, 1):
            adj = sum(b[i-1] == b[i] == sign for i in V)
            same = (h == ([0, 0] if sign == 1 else [3, 3]))
            opposite = sorted(h) == [0, 3]
            assert Q+84 >= 4*(n+adj+3*opposite-6*same)
            if sign == -1:
                key = tuple(h)
                mins[key] = min(mins.get(key, 100), (Q+84)//4-n-adj)
    assert best == -84
    assert [[mins[i, j] for j in range(4)] for i in range(4)] == [
        [0, 2, 3, 3], [2, 2, 2, 2], [3, 2, 2, 0], [3, 2, 0, -6]]
    assert F(108+best, 288) == F(1, 12)
    # Twelve half-labels. A selected L half reverses its destination pair.
    types = [(i, h) for i in V for h in (0, 1)]

    def color(x, y):
        i, h = x
        j, l = y
        if i//3 == j//3:
            return i == j
        if i > j:
            return color(y, x)
        return not (j == i+3 and h)

    def error(t):
        mixed = len({color(x, y) for x, y in comb(t, 2)}) > 1
        return mixed != old(tuple(x[0] for x in t))
    witness = F(sum(error(t) for t in product(types, repeat=3)), len(types)**3)
    assert 108-84-3 == 108-87
    assert witness == F(108-87, 288) == F(7, 96) == F(126, 1728)
    assert 1-F(9, 36) == F(3, 4) and F(9, 2)*2 == 9
    assert all(sum(old((i, j, k)) for j, k in product(V, repeat=2)) == 27 for i in V)
    assert choose(12+4, 5) == 4368
    assert not any(all(len({color(x, y) for x, y in comb(t, 2)}) > 1 for t in comb(five, 3))
                   for five in cwr(types, 5))
    print('Edit: 32768 signed graphs; coarse 1/12, arbitrary 7/96 (attained).')


def two_classes():
    """Independent homogeneous-polynomial check of b <= 2 sqrt(ac)."""
    def mul(u, v):
        out = [0]*(len(u)+len(v)-1)
        for i, x in enumerate(u):
            for j, y in enumerate(v):
                out[i+j] += x*y
        return out

    def left(p):
        # Coefficients indexed by the exponent of y. Substitute x = X + Y, y = Y.
        return [sum(p[i]*choose(len(p)-1-i, k-i) for i in range(k+1))
                for k in range(len(p))]

    def right(p): return left(p[::-1])[::-1]

    def check(B, Q, depth):
        if max(B) <= 0 or min(Q) >= 0:
            return
        assert depth > 0
        for piece in (left, right):
            check(piece(B), piece(Q), depth-1)
    tested = 0
    for i, j, e, both in product(range(7), range(7), range(7), range(2)):
        if both and i+j+e > 12:
            continue
        a = [max(i-3, 0)**2, max(j-3, 0)**2]
        if both and e == 6 and i+j == 6:
            # x>=y, so the extra lower bound on k1+k2 can be assigned to y.
            a[1] = max(a[1], i*i+j*j-18-a[0])
        B = [2*i-9, 4*e-18, 2*j-9]  # 2b
        C = [1, -1, -1 if both else 3, 1]  # lower bound on 4c
        Q = [4*u-v for u, v in zip(mul(a, C), mul(B, B))]
        check(left(B), left(Q), 5)
        tested += 1
    assert tested == 630
    print('Two-class polynomial checks:', tested)


def barrier(t):
    # Directly test the three necessary witnesses in the whole-destination rule.
    A = range(t)

    def witness(occ, omits):
        vertices = [(i, j) for i, n in enumerate(occ) for j in range(n)]
        assert len(vertices) == t+1
        for u in comb(vertices, 3):
            labels = [i for i, j in u]
            if len(set(labels)) != 2:
                continue
            i = next(i for i in labels if labels.count(i) == 2)
            j = next(j for j in labels if j != i)
            assert j not in omits[i]
    for i in A:
        witness([1+(i == k) for k in A], {i: set()})
        for d in A:
            if d == i:
                continue
            witness([1+2*(k == i)-(k == d) for k in A], {i: {d}})
            for j in A:
                if j not in (i, d):
                    witness([1+(k in (i, j))-(k == d) for k in A], {i: {d}, j: {d}})
    # All destination masks on a sampled triangle, keeping or omitting it.
    # By permutation the first slot suffices. Then place one profile per slot.
    choices = range(1, 1 << (t-1))
    local = {}
    tested = 0
    for a, b, c in product(choices, repeat=3):
        cheap = 0
        for x in (a, b, c):
            if not x & (x-1):
                cheap |= x
        expense = pop(a)+pop(b)+pop(c)-3
        for keep in (0, 1):
            tested += 1
            if keep and pop(a | b | c) == 1:
                continue
            local[cheap] = max(local.get(cheap, -100), keep-expense)
    assert tested == 2*((1 << (t-1))-1)**3
    # A sampled cheap set is a subset of the slot's global cheap set.
    dp = {0: 0}
    for i in A:
        nextdp = {}
        for mask, gain in local.items():
            low = (1 << i)-1
            use = (mask & low) | ((mask & ~low) << 1)
            assert not use & (1 << i) and use < 1 << t
            for seen, value in dp.items():
                if not seen & use:
                    new = seen | use
                    nextdp[new] = max(nextdp.get(new, -1000), value+gain)
        dp = nextdp
    assert max(dp.values()) == 0
    # All single-destination permutations. Check reverse ordering on small weights.
    derangements = 0
    occupancies = list(cwr_counts(t, t+1))
    assert set(occupancies) == {v for v in product(range(3), repeat=t) if sum(v) == t+1}
    for s in permutations(A):
        if any(i == s[i] for i in A):
            continue
        derangements += 1
        assert not any(all(v[i] != 2 or not v[s[i]] for i in A) for v in occupancies)
    for w in cwr(range(1, 5), t):
        rev = sum(x**3+3*x*x*y for x, y in zip(w, reversed(w)))
        assert 2*rev == sum((x+y)**3 for x, y in zip(w, reversed(w)))
        assert rev*t*t >= 4*sum(w)**3
    # Finite equal slots of size two give a counterexample to an unqualified
    # assertion about ordinary finite edge density.
    assert F(2*t, choose(2*t, 3)) < F(4, t*t)
    for n in range(2, 8):
        assert n*choose(n, 2) >= 3*choose(n, 3)

        def missing(u):
            i, j, k = sorted(u)
            if i == k:
                return True
            if i == j:
                return k == (i+1) % t
            if j == k:
                return i == (k+1) % t
            return False
        assert sum(missing(u) for u in comb(
            [i for i in A for _ in range(n)], 3)) == t*(choose(n, 3)+n*choose(n, 2))
    assert (tested, derangements) == {4: (686, 9), 5: (
        6750, 44), 6: (59582, 265), 7: (500094, 1854)}[t]
    print('t =', t, 'local tests', tested, 'max gain',
          max(dp.values()), 'derangements', derangements)


def cwr_counts(n, total):
    if n == 0:
        if not total:
            yield ()
        return
    for a in range(max(0, total-2*(n-1)), min(2, total)+1):
        for rest in cwr_counts(n-1, total-a):
            yield (a,)+rest


def entropy():
    # Count types actually needed by the doubled-label event, both parities.
    for t in range(4, 25):
        d, s = divmod(t+1, 2)
        vertices = [i for i in range(d) for _ in range(2)]+[d]*s
        needed = set(comb(vertices, 3))
        assert sum(i == j or j == k for i, j, k in needed) == d*(d+s-1)
        assert sum(i < j < k for i, j, k in needed) == choose(d+s, 3)
    # Polynomial coefficients of 12a-5-4a^2 = (2a-1)(5-2a).
    assert (-1*5, 2*5+2, 2*(-2)) == (-5, 12, -4)
    cutoff = F(5, 2)
    assert 12*(1-1/cutoff) > 4 and F(12, 48)/F(1, 2) <= 1
    print('Entropy endpoints and factor checks passed.')


def lift_bound():
    """Optimize over nested profiles and bound all feasible exterior parameters
    at the stated six masses and p, including negative b or u.
    """
    *w, h, p, b, u, y = [F(x, 10**10) for x in LIFT]
    z = sum(w)
    d = [sum(x for x, r in zip(w, row) if r == '0') for row in RED]
    g, lam = (1+2*p-d[i]-d[i+1] for i in (2, 4))
    opt = (d[0]-d[5])/2
    assert opt == h and 0 < opt < lam and lam+w[0] < w[5]
    assert 1+2*p-d[0]-d[4]+lam == 2*(lam-opt) > 0
    cost = sum(w[i]*w[j] for i, j in product(range(6), repeat=2) if K[i][j] == '1')
    G = sum(v*(x-(p-x)**2) for v, x in zip(w, d))-cost+sum(w[i] for i in D)-(1+p)**2
    G += (g**3+lam**3)/3+2*w[0]*opt**2
    assert 0 < G < F('2.47') and 6 < p < 7 and z > 17
    assert G < 4*p and 9*G < p*p and (z-3-p)*(p-1)**2 > G
    assert 3-z+2*p < 0
    # Cubic identity for the shifted errors and the two Cauchy steps.
    for a, u, b in product(map(F, range(4)), repeat=3):
        c, B = a-2*u, a+2*u
        W = a+c
        fixed = W**3/12+(B**3+2*a**3)/3+B**2*c+2*a**3+a*(a**2+c**2)+2*u*a**2
        assert fixed == 20*a**3/3+3*W*u**2
        q = p+b
        s = a-z-q
        y = c-1-p
        assert q*(q+z-1-2*u)-y*b == p*(p+z-1)-2*p*u-(s-2*p)*b
        assert y+q+(s-2*p)**2/s+p == 2*a-1-2*u-z-4*p+4*p*p/s
    # The Cauchy denominator remains defined at s=2p, even if b != 0.
    s, b, u = 2*p, F(1), F(0)
    q = p+b
    a = s+z+q
    y = a-1-p
    assert q*(q+z-1)-y*b == p*(p+z-1)
    assert y+q+(s-2*p)**2/s+p == y+q+p == 2*a-1-z-4*p+4*p*p/s
    for n in range(1, 8):
        v = F(2, 2*n+1)
        assert n*v**3/12+(1-n*v)**3/3 == F(1, 3*(2*n+1)**2)
    R0 = p*(p+z-1)
    a = 2*R0**2/(3*G)
    assert 3*(G-R0**2/(2*a))/(5*a)**3 < F('3.722e-14') < DELTA6
    lift = limit(LIFT, False)
    assert F('3.686621e-14') < lift < F('3.686622e-14')
    assert F('1.011458') < DELTA6/lift < F('1.011459')
    assert abs((DELTA6/lift-1)*100-F('1.146')) < F('0.0005')
    assert limit(DIRECT, True) == DELTA6
    assert stairs(DIRECT, True, 6).f == F(35051977115, 10461554196483)


def regular():
    x = F(5, 9)
    assert x*(5-2*x-3*x**2)/4 == F(100, 243)
    # Polynomial identities, degree at most three in each variable.
    for u, x in product(map(F, range(4)), repeat=2):
        assert x**2*(7-3*x)-4 == (x-1)*(2-x)*(3*x+2)
        assert 3*u-u*u-1+x*(u-2)-x*x == (5-2*x-3*x*x)/4-(u-(3+x)/2)**2
        assert 243*x*(5-2*x-3*x*x) + (9*x-5)**2*(9*x+16) == 400
        assert 5-2*x-3*x*x == (1-x)*(5+3*x)


def main():
    comparisons()
    five_certificates()
    threshold_check()
    lift_bound()
    determinant_arithmetic()
    analytic_rank()
    small_support()
    large_support()
    preliminary()
    centered()
    family()
    edit()
    double_checks()
    sampled_links()
    two_classes()
    regular()
    link_checks()
    for t in range(4, 8):
        barrier(t)
    entropy()
    print("All exact checks passed.")


if __name__ == '__main__':
    main()
