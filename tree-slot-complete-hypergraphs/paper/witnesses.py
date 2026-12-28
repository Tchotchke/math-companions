#!/usr/bin/env python3
"""Projective markings, circular words, and pair-color constructions for k=6,...,12."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations as C, combinations_with_replacement as R, permutations, product
from math import comb, factorial, prod, isqrt

if not __debug__:
    raise RuntimeError("assertions required")


def display(label, x, exact=True):
    assert isinstance(x, F)
    v = x.numerator * 10**14 // x.denominator
    print(label, x if exact else '', f'{v//10**14}.{v%10**14:014d} truncated')


# ----- A block with d triple colors has at least n-2 colors on n
# independent vertices. Hence it has capacity <= d+2.
def partitions(n, t=()):
    if len(t) == n:
        yield t
    else:
        for i in range(max(t, default=-1)+2):
            yield from partitions(n, t+(i,))


def markings(n):
    # Projective plane, repeated labels allowed but never form a marked triple.
    for t in partitions(n):
        r = len(set(t))
        triples = list(C(range(r), 3))
        for v in product(range(2), repeat=len(triples)):
            lines = {a for a, b in zip(triples, v) if b}
            if any(sum(a in lines for a in C(q, 3)) in (2, 3)
                   for q in C(range(r), 4)):
                continue
            yield r, len(lines), {a for a in C(range(n), 3)
                                  if tuple(sorted(t[i] for i in a)) in lines}


@lru_cache(None)
def inner_patterns():
    hist = Counter()
    for n in (3, 4, 5):
        for x in range(n+1):
            keys = list(product(range(x), range(x, n)))
            for r, l, marks in markings(x):
                for bits in product((0, 1), repeat=len(keys)):
                    M = dict(zip(keys, bits))

                    def hit(q):
                        a = tuple(i for i in q if i < x)
                        b = tuple(i for i in q if i >= x)
                        if len(a) == 4:
                            return sum(t in marks for t in C(q, 3)) in (0, 4)
                        if len(a) == 3:
                            return a in marks
                        if len(a) == 2:
                            return sum(M[e] for e in product(a, b)) % 2 == 0
                        return not a

                    def dear(t):
                        a = tuple(i for i in t if i < x)
                        b = tuple(i for i in t if i >= x)
                        if len(a) == 3:
                            return a not in marks
                        return len(a) == 1 and M[a[0], b[0]] == M[a[0], b[1]]

                    covered = any(hit(q) for q in C(range(n), 4))
                    colors = {dear(t) for t in C(range(n), 3)}
                    assert covered or len(colors) >= n-2
                    hist[n, x, r, l, covered if n == 4 else True in colors] += 1
    print('Marked inner patterns', sum(hist.values()))
    return hist


@lru_cache(None)
def marked_law(s):
    # PG(2,s) over a prime field. For 4 distinct labels, exactly one
    # SPECIFIED triple collinear costs N(N-1)(K-2)(N-K) assignments.
    assert not s or (s >= 2 and all(s % j for j in range(2, isqrt(s)+1)))
    N, K = s*s+s+1, s+1
    h = F((N-1)*(K-2), N*N) if s else F()
    j = F(2*K-3, 2*N) if s else F()
    totals, yes = Counter(), Counter()
    for (n, x, r, l, ok), count in inner_patterns().items():
        if n == 5:
            continue
        ways = prod(N-i for i in range(r))
        m = N*(N-1)*(K-2)
        if r == 3:
            ways = (ways-m, m)[l]
        if r == 4:
            one, four = m*(N-K), m*(K-3)
            ways = {0: ways-4*one-four, 1: one, 4: four}[l]
        pr = F(ways, N**x) if s else F(int(r == x and not l))
        assert pr >= 0
        w = pr*F(count, 2**(x*(n-x)))
        totals[n, x] += w
        if ok:
            yes[n, x] += w
    assert len(totals) == 9 and set(totals.values()) == {1}
    assert [yes[3, i] for i in range(4)] == [0, F(1, 2), 0, 1-h]
    assert [yes[4, i] for i in range(5)] == [1, 0, F(1, 2), h, 1-4*h*(1-j)]
    return h, j


def pair_cost(w, c, p, s):
    # Price includes outgoing triples, using the two cheapest destinations.
    assert len(c) >= 2 and 0 <= p <= 1
    a, b = w*p, w*(1-p)
    h, j = marked_law(s)
    dear = a**3*(1-h) + F(3, 2)*a*b*b
    cover = a**4+b**4+3*a*a*b*b+4*h*a**3*(b-a*(1-j))
    return cover+4*(c[0]*w**3+(c[1]-c[0])*dear)


def row_colors(bits, tags, flag, full):
    return tuple(0 if bits[i] != bits[j] else
                 flag if full else 2 if bits[i] == 0 and tags[i] != tags[j] else 1
                 for i, j in C(range(len(bits)), 2))


@lru_cache(None)
def check_node(d, full):
    # A pure A sample uses colors excluding 0. Pure B excludes 1, or
    # consists only of color 0 if complete. Test every independent A,B
    # state, including the first impossible size d+3.
    assert 2 <= d <= 3 and (full or d == 3)
    count = 0
    for y in range(1, (3 if full else d+1)+1):
        for tags in R((0,) if full else (0, 1), y):
            rows = {row_colors(v, tags, f, full)
                    for v in product((0, 1), repeat=y)
                    for f in (range(1, d) if full else (2,))}
            for x in range(1, min(d+1, d+3-y)+1):
                # Exclude every row multiset having a rectangle hit.
                for matrix in R(sorted(rows), x):
                    if any(len(set(col)) < x for col in zip(*matrix)):
                        continue
                    mixed = {u for row in matrix for u in row}
                    if x >= 2:
                        mixed.add(0)
                    for a in C(range(1, d), max(0, x-2)):
                        for b in C([0] if full else [0]+list(range(2, d)), max(0, y-2)):
                            assert x+y < 6 and len(mixed.union(a, b)) >= x+y-2
                            count += 1
    print('Independent node states', d, 'full' if full else 'split', count)


def mixed_cost(a, b, c, bias):
    full = bias is None
    d = len(c)
    check_node(d, full)
    z = F(1, 2) if full else F(1, 2)-bias
    assert 0 <= z <= 1 and a and b
    if full:
        # Choose flag probabilities by projecting the price vector onto
        # the simplex. Optimality of this choice isn't needed.
        for k in range(d-1, 0, -1):
            mean = sum(c[1:k+1])/k
            flags = {i: F(1, k)+2*(mean-c[i])/a for i in range(1, k+1)}
            if min(flags.values()) >= 0:
                break
    else:
        flags = {2: F(1)}
    assert sum(flags.values()) == 1 and min(flags.values()) >= 0
    # Given both B tags, distinct A rows are independent.
    cover = dear = F()
    for tags in product((0, 1), repeat=2):
        hist = Counter()
        for v in product((0, 1), repeat=2):
            for f, weight in flags.items():
                col, = row_colors(v, tags, f, full)
                hist[col] += weight*z**v.count(0)*(1-z)**v.count(1)
        assert sum(hist.values()) == 1
        cover += sum(u*u for u in hist.values())/4
        dear += sum(c[i]*u for i, u in hist.items())/4
    return 6*a*a*b*b*cover+12*(a*a*b*c[0]+a*b*b*dear)


# A tree is complete (None), a marked pair ('P', split, order),
# a full-B node ('F', split, left), or a split-B node ('S', split, bias, left, right).
def cost(w, c, tree, marks=True):
    assert w > 0 and list(c) == sorted(c) and c
    if tree is None:
        return w**4+4*w**3*c[0]
    mode, split, *rest = tree
    p = F(split, 1000)
    if mode == 'P':
        return pair_cost(w, c, p, rest[0] if marks else 0)
    a, b = p*w, (1-p)*w
    if mode == 'F':
        bias, left, right = None, rest[0], None
    else:
        assert mode == 'S'
        bias, left, right = F(rest[0], 1000), rest[1], rest[2]
    return (mixed_cost(a, b, c, bias)+cost(a, c[1:], left, marks)
            +cost(b, (c[0],) if mode == 'F' else c[:1]+c[2:], right, marks))


def P(p, s=0):
    return ('P', p, s)


def full(p, t=None):
    return ('F', p, t)


def split(p, u, t, v):
    return ('S', p, u, t, v)


def six():
    V = range(8)
    planes = [set(t) for t in C(V, 4) if t[0]^t[1]^t[2] == t[3]]
    assert len(planes) == 14
    # Integer leaf masses, bias in thousandths, two projective orders.
    # The compressed option uses only the orders 5, 11, 23.
    rows = [
        ('4567 1256 2345', 3170, 3419,    0, 7287,  0, 113,  0),
        ('4567 0356 2345', 3084, 4073,    0, 7036,  0,  11,  0),
        ('4567 0356 1346', 2785, 4091,    0, 7199,  0,   5,  0),
        ('4567 1256 0145', 2643, 3368,    0, 7127,  0,  11,  0),
        ('0356 1256 1357', 2299, 3026, 2450, 4007, 67,   7,  5),
        ('1346 0246 2367', 1365, 1423, 3321, 3811,  9, 199, 31),
        ('2345 0145 1357', 1456, 1519, 3406, 4043,  7, 359, 23),
        ('0356 1256 2345', 1898, 2124, 3786, 4784, 21,  47, 13)]
    orders = set()

    def build(row, short):
        targets, a, b, c, d, z, l, h = row
        if short:
            l = {5: 5, 7: 11, 11: 11}.get(l, 0)
            h = {13: 11, 31: 23}.get(h, h)
            orders.update(s for s in (l, h) if s)
        x = F(1000*(a+b), a+b+c+d)
        left = P(F(1000*a, a+b), l)
        t = split(x, z, left, P(F(1000*c, c+d), h)) if c else full(x, left)
        return a+b+c+d, targets, t
    data = [build(row, False) for row in rows]
    assert sum(t[0] for t in data) == 100000
    w = [F(t[0], sum(x[0] for x in data)) for t in data]
    targets = [[set(map(int, s)) for s in row.split()] for _, row, _ in data]
    for i, row in enumerate(targets):
        assert len(row) == 3 and all(t in planes and i not in t for t in row)
    freq = Counter()
    for q in R(V, 6):
        cnt = Counter(q)
        if any(e <= cnt.keys() for e in planes):
            freq['plane'] += 1
        elif sum(t >= 2 for t in cnt.values()) >= 2:
            freq['double'] += 1
        else:
            i = max(cnt, key=cnt.get)
            n = cnt[i]
            assert n >= 3
            if n == 6:
                # Each root construction uses exactly this three-color
                # palette. Its certified n-2 inequality rules out six.
                assert n-2 > len(targets[i])
            else:
                for selected in C(targets[i], n-2):
                    assert set(q).intersection(set().union(*selected))
            freq[n] += 1
    assert sum(freq.values()) == 1716
    print('Outer six-multisets', dict(freq))
    base = 24*sum(prod(w[i] for i in e) for e in planes)+6*sum(a*a*b*b for a, b in C(w, 2))
    def score(short):
        return base+sum(cost(w[i], tuple(sum(w[j] for j in t) for t in targets[i]),
                             build(row, short)[2]) for i, row in enumerate(rows))
    ans, simple = score(False), score(True)
    display('t6 three orders', simple)
    display('t6', ans)
    assert ans < F(153899874, 10**9) < simple < F(153899876, 10**9) < F(153899878205, 10**12)
    assert orders == {5, 11, 23}
    assert simple < F(153899875587, 10**12)
    return ans, simple


# ----- k = 3m+1. Keep the first digit. Erase unary runs below the root.
D = range(4)
ALL = frozenset(D)
COL = frozenset((1, 2, 3))


@lru_cache(None)
def tries(n, root=True):
    if n <= 1 and not root:
        return (((),),) if n else ((),)
    out = []
    for heads in R(D, n):
        if not root and heads[0] == heads[-1]:
            continue
        for subs in product(*(tries(heads.count(i), False) for i in D)):
            out.append(tuple((i,)+t for i in D for t in subs[i]))
    return tuple(out)


@lru_cache(None)
def mass(words, root=True):
    n = len(words)
    if not root and n <= 1:
        return F(1)
    sons = [tuple(w[1:] for w in words if w[0] == i) for i in D]
    orders = factorial(n)//prod(factorial(len(s)) for s in sons)
    return F(orders, 4**n-(0 if root else 4))*prod(mass(s, False) for s in sons)


@lru_cache(None)
def key(x, y):
    return next((i, a^b) for i, (a, b) in enumerate(zip(x, y)) if a != b)


@lru_cache(None)
def actions(t):
    # (labels hit by triple, exterior XORs covered in the 3+1 rule).
    pairs = [(key(x, y), x[0]) for x, y in C(t, 2)]
    (d, c), a = max(pairs)
    (e, j), _ = min(pairs)
    if d == e:
        return frozenset(), frozenset()
    if e == 0:         # 2+1, not a pure triple
        L = frozenset((a, a^c))
        return (L if c == j else ALL-L), frozenset()
    if c == j:         # all pair colors agree
        return ALL-{a, a^c}, COL-{c}
    v = c if (c-j) % 3 == 1 else j
    return frozenset((a, a^v)), frozenset((v,))


@lru_cache(None)
def word_edge(q):
    # Group by first digit before extracting any pair. A 2+2 split
    # has no preferred side, so break ties by the digit itself.
    parts = sorted(Counter(w[0] for w in q).items(), key=lambda x: (-x[1], x[0]))
    a, n = parts[0]
    if n == 4:
        labels, shifts = zip(*(actions(t) for t in C(q, 3)))
        return (frozenset().union(*labels) != ALL or
                frozenset().union(*shifts) != COL)
    left = tuple(w for w in q if w[0] == a)
    if n == 3:
        return a^parts[1][0] in actions(left)[1]
    if n == 2:
        c = key(*left)[1]
        if len(parts) == 2:
            right = tuple(w for w in q if w[0] != a)
            return c != key(*right)[1] or c == a^parts[1][0]
        return a^c not in dict(parts)
    return True


def printed_orientation():
    """Sidorenko, Proposition 6.1. Test the printed rule and its reversal.

    In each of two layers all vertices lie in column 0. Consequently
    neither four distinct columns nor two doubled columns are possible.
    For 2+2 across layers the target columns coincide, excluding E2
    in both directions. Only E0 and E1 can occur on these vertices.
    """
    vertices = [(0, (0, 0)), (0, (0, 1)), (0, (0, 2)), (0, (2, 0)),
                (1, (0, 0)), (1, (0, 1)), (1, (0, 2))]
    assert len(set(vertices)) == 7

    def hit(quartet, reverse):
        parts = [tuple(w for layer, w in quartet if layer == i) for i in (0, 1)]
        words = max(parts, key=len)
        if len(words) == 4:
            return sum(w[0] < 2 for w in words) % 2 == 0
        if len(words) == 2:
            return False
        # The apex x is the unique word separated earlier than y and z.
        for x in words:
            y, z = (w for w in words if w != x)
            depth, c = key(y, z)
            if key(x, y)[0] == key(x, z)[0] < depth:
                same_half = x[0] // 2 == y[0] // 2
                in_line = 0 in (y[0], y[0] ^ c)
                return in_line == (same_half != reverse)
        return False  # rainbow triple

    quartets = list(C(vertices, 4))
    assert len(quartets) == 35
    counts = tuple(sum(hit(q, reverse) for q in quartets) for reverse in (False, True))
    assert counts == (0, 9)
    print('Proposition 6.1, edges on seven vertices (printed, reversed)', counts)


def circle():
    printed_orientation()
    totals = Counter()
    by_shape = Counter()
    # The 1+4 case is forced by all four distinct column labels.
    mixed = len(tries(1))
    for n in (2, 3, 4):
        den = F()
        for w in tries(n):
            labels = frozenset().union(*(actions(t)[0] for t in C(w, 3)))
            colors = {key(x, y)[1] for x, y in C(w, 2)}
            edge = n == 4 and word_edge(w)
            if n == 3:
                assert all(actions(t) == actions(w) for t in permutations(w))
            if n == 4:
                assert all(word_edge(t) == edge for t in permutations(w))
            for s in C(D, 5-n):
                assert edge or labels.intersection(s) or any(a^b in colors for a, b in C(s, 2))
                mixed += 1
            pr = mass(w)
            den += pr
            if n == 2:
                totals[n] += pr*sum(i^j in colors for i, j in product(D, repeat=2))
            if n == 3:
                totals[n] += pr*len(labels)
            if edge:
                totals[n] += pr
                shape = tuple(sorted(Counter(v[0] for v in w).values()))
                by_shape[shape] += pr
        assert den == 1
    assert mixed == 26424
    assert by_shape == {(1, 1, 1, 1): F(3, 32), (1, 1, 2): F(3, 16),
                        (2, 2): F(7, 64), (1, 3): F(1, 20), (4,): F(67, 6720)}
    for w in tries(5):
        assert any(word_edge(q) for q in C(w, 4))
    sizes = [len(tries(n)) for n in range(2, 6)]
    assert sizes == [30, 380, 6005, 106260]
    print('Trie counts', sizes, 'mixed and pure costs', dict(totals))
    assert (totals[2], totals[3], totals[4]) == (4, F(6, 5), F(757, 1680))
    for b, g, c in product(D, range(5), D):
        if bool(b) == bool(g) and g+c <= 4:
            assert b+g-int(bool(b)) <= 3+b-c
    coefficient = (24+36+4*totals[4]+16*totals[3]+24*totals[2])/256
    display('t(3m+1) coefficient', coefficient)
    display('t7', coefficient/8)
    display('t10 circular', coefficient/27)
    assert coefficient == F(74341, 107520)
    assert coefficient/8 == F(74341, 860160) < F(74359, 860160)
    return coefficient


# ----- A component carries states (size, pair colors, empty targets),
# unnormalized pair masses by color, and its already paid fourth-order cost.
EMPTY = frozenset()
ZERO = (0, EMPTY, EMPTY)


def join(parts, fresh=None):
    # All same-color 2+2 collisions across parts are covered. At a binary
    # node the crossing pairs acquire a fresh color. At the top they are unused.
    if fresh is not None:
        assert len(parts) == 2 and all(fresh not in p[1] for p in parts)
    states = {ZERO}
    pairs = Counter()
    total = F()
    for sub, z, price in parts:
        next_states = set()
        for (a, u, s), (b, v, t) in product(states, sub):
            if u & v:
                continue
            extra = {fresh} if fresh is not None and a and b else EMPTY
            next_states.add((a+b, u | v | extra, s | t))
        states = next_states
        total += price+6*sum(pairs[i]*x for i, x in z.items())
        pairs.update(z)
    return states, pairs, total


def binary(h, a, b, left, right):
    assert sum(left[1].values()) == a*a and sum(right[1].values()) == b*b
    states, z, price = join([left, right], h)
    z[h] = 2*a*b
    return states, z, price


def group_check(k, weights, parts):
    # Check all projected occupancies directly, remembering the identities
    # of occupied groups, and ruling out an occupied triple destination.
    assert sum(weights) == 1 and min(weights) > 0 and len(weights) == len(parts)
    dp = {(0, EMPTY, EMPTY, EMPTY)}
    for i, (sub, z, _) in enumerate(parts):
        assert sum(z.values()) == weights[i]**2
        nxt = set()
        for b, v, t in sub:
            assert i not in t and t <= set(range(len(parts)))
            assert v <= set(z)
            assert b <= bool(b)+len(v)+len(t)
            for a, u, s, occupied in dp:
                if u & v or (b and i in s) or occupied & t:
                    continue
                occ = occupied | {i} if b else occupied
                nxt.add((a+b, u | v, s | t, occ))
        dp = nxt
    assert max(a for a, *_ in dp) == k-1
    print('Joint states', k, [len(sub) for sub, _, _ in parts], len(dp))
    # Charge exactly the cross-group collisions, without the state product.
    return sum(p[2] for p in parts)+6*sum(
        sum(x*y[i] for i, x in z.items())
        for (_, z, _), (_, y, _) in C(parts, 2))


def polygon(masses, r, h, l, dest, tree, weights):
    # Four cells with high and middle, or a pentagon and its complement.
    n = len(masses)
    assert n in (4, 5) and len({r, h, l}) == 3
    assert len(set(dest)) == len(dest)
    d = len(dest)
    assert d == (1 if tree is None else 2 if tree[0] == 'P' else 3)

    def color(i, j):
        if i == j:
            return r
        if n == 4:
            return h if i//2 != j//2 else l
        return h if (i-j) % 5 in (1, 4) else l

    # Four distinct cells and 2+2 are edges. An independent cell of
    # multiplicity g >= 3 therefore uses at least g-2 destinations.
    states = set()
    for mask in range(1 << n):
        occupied = [i for i in range(n) if mask >> i & 1]
        if len(occupied) >= 4:
            continue
        for i in occupied or [None]:
            for extra in range(d+2) if occupied else [0]:
                seq = occupied+[i]*extra
                v = frozenset(color(*e) for e in C(seq, 2))
                for t in C(dest, max(0, extra-1)):
                    states.add((len(seq), v, frozenset(t)))
    pairs = Counter()
    for i, j in product(range(n), repeat=2):
        pairs[color(i, j)] += masses[i]*masses[j]
    price = sum(cost(w, tuple(weights[j] for j in dest), tree) for w in masses)
    price += 24*sum(prod(t) for t in C(masses, 4))
    price += 6*sum(x*x*y*y for x, y in C(masses, 2))
    return states, pairs, price


@lru_cache(None)
def graph_patterns():
    # A pair graph on a half. Cover a K4 if monochromatic or with
    # no monochromatic triangle. Mono triangles send to their color's target.
    live = set()
    hist = Counter()
    for n in range(2, 7):
        edges = list(C(range(n), 2))
        for bits in product((0, 1), repeat=len(edges)):
            col = dict(zip(edges, bits))
            mono = {t: col[t[:2]] for t in C(range(n), 3)
                    if len({col[e] for e in C(t, 2)}) == 1}
            hit = any(len({col[e] for e in C(q, 2)}) == 1
                      or not any(t in mono for t in C(q, 3)) for q in C(range(n), 4))
            if n <= 4:
                hist[n, bits, hit, frozenset(mono.values())] += 1
            if not hit:
                assert n <= 5 and n <= 1+len(set(bits))+len(set(mono.values()))
                live.add((n, frozenset(bits), frozenset(mono.values())))
    print('Half graph cases', sum(2**comb(n, 2) for n in range(2, 7)))
    return live, hist


def random_half(a, colors, targets, weights, p, bias):
    # iid fair vertex tags. Edge bits are independent given the tags.
    assert len(set(colors)) == len(set(targets)) == 2 and 0 <= p-bias <= p+bias <= 1
    live, hist = graph_patterns()
    states = {ZERO, (1, EMPTY, EMPTY)}
    for n, v, t in live:
        states.add((n, frozenset(colors[i] for i in v), frozenset(targets[i] for i in t)))
    pairs, den = Counter(), Counter()
    price = F()
    for (n, bits, hit, mono), count in hist.items():
        pr = F()
        for tags in product(range(2), repeat=n):
            w = F(count, 2**n)
            for (i, j), bit in zip(C(range(n), 2), bits):
                z = p+bias if tags[i] == tags[j] else p-bias
                w *= 1-z if bit else z
            pr += w
        den[n] += pr
        if n == 2:
            pairs[colors[bits[0]]] += pr*a*a
        elif n == 3:
            price += 4*pr*a**3*sum(weights[targets[i]] for i in mono)
        elif hit:
            price += pr*a**4
    assert all(den[i] == 1 for i in (2, 3, 4))
    return states, pairs, price


def fractions(t):
    return [F(x, sum(t)) for x in t]


def eight():
    w = fractions([252253, 257657, 245441, 244649])
    parts = []
    for i, to, p, b in [(0, (2, 3), 474, 72), (1, (0, 3), 478, 0)]:
        a = w[i]/2
        child = random_half(a, (1-i, 2), to, w, F(p, 1000), F(b, 1000))
        parts.append(binary(i, a, a, child, child))
    parts.append(polygon([w[2]/5]*5, 0, 1, 2, (0, 1), P(453, 53), w))
    parts.append(polygon([w[3]/5]*5, 1, 0, 2, (2,), None, w))
    ans = group_check(8, w, parts)
    display('t8', ans)
    # Independent algebraic recount. Condition on vertex signs in each
    # random half, or expand the monochromatic triangle and K4 moments.
    a, b, c, d = w
    def half(x, p, z, l, h):
        q = 1-p
        f = (p**6+q**6+3*p**4*q*q+3*q**4*p*p+12*p**3*q**3
             +(12*(p*p-q*q)-8*(p**3-q**3))*z**3+12*p*q*z**4)
        return (x**4*(f+3*(p*p+q*q))/8 +
                x**3*((p**3+z**3)*l+(q**3-z**3)*h))
    p, q = F(474, 1000), F(478, 1000)
    internal = half(a, p, F(72, 1000), c, d) + half(b, q, 0, a, d)
    internal += 180*(c/5)**4+185*(d/5)**4+4*d**3*c/25
    vectors = [(a*a/2, a*a*p/2, a*a*(1-p)/2), (b*b*q/2, b*b/2, b*b*(1-q)/2),
               (c*c/5, 2*c*c/5, 2*c*c/5), (2*d*d/5, d*d/5, 2*d*d/5)]
    core = internal+6*sum(sum(x*y for x, y in zip(u, v)) for u, v in C(vectors, 2))
    def marked(s):
        return core+5*pair_cost(c/5, (a, b), F(453, 1000), s)
    assert ans == marked(53) < marked(0) < marked(19)
    assert marked(19) == F(420258610031084882205328171899243648249753231,
                           8001496093750000000000000000000000000000000000)
    display('t8 without marks', marked(0), False)
    assert F(525, 10000) < ans < F(525225, 10**7) < F(52857336496, 10**12)
    return ans


def small_targets():
    # On the original sixteen cells, isolate a triple in cell t. Other
    # cells have multiplicity <=2. Enumerate independent 8-multisets
    # BEFORE adding that triple's outgoing edges.
    high, rep = (0, 0, 1, 2), (1, 2, 2, 1)

    def col(i, x, y):
        if x == y:
            return rep[i]
        return high[i] if x//2 != y//2 else 3-high[i]-rep[i]

    def choices(i, t):
        for n in range(1, 4):
            for b in C(D, n):
                for j in ([t % 4] if i == t//4 else [None, *b]):
                    if j is not None and j not in b:
                        continue
                    q = list(b)+([] if j is None else [j]*(2 if i == t//4 else 1))
                    v = {col(i, x, y) for x, y in C(q, 2)}
                    yield len(q), v, sum(1 << (4*i+x) for x in b)

    counts = []
    for t in range(16):
        bases = set()
        opts = [list(choices(i, t)) for i in D]

        def extend(i, n, colors, mask):
            if n+4-i > 8:
                return
            if i == 4:
                if n == 8:
                    bases.add(mask ^ (1 << t))
                return
            for b, v, s in opts[i]:
                if not colors & v:
                    extend(i+1, n+b, colors | v, mask | s)

        # All four groups must be occupied by the pair-color count.
        extend(0, 0, set(), 0)
        counts.append(len(bases))
        good = set()
        for size in range(5):
            for target in C(sorted(set(range(16))-{t}), size):
                x = sum(1 << j for j in target)
                if all(b & x for b in bases):
                    good.add(x)
        assert good == {15 << (4*i) for i in D if i != t//4}
    print('16-cell single-triple supports', counts)


def controls():
    small_targets()
    # The original 16-cell topology, with and without a three-target group.
    for v, rows in [
            ([236525, 236525, 263475, 263475],
             [(1, 0, (1, 2), ('P', F(327981, 1000), 0)), (2, 0, (0, 3), ('P', F(327981, 1000), 0)),
              (2, 1, (0, 3), ('P', F(348660, 1000), 0)), (1, 2, (1, 2), ('P', F(348660, 1000), 0))]),
            ([26712, 23296, 26318, 23674],
             [(0, 1, (3, 2), P(375, 5)), (0, 2, (3, 2, 0), full(397, P(446, 13))),
              (1, 0, (1,), None), (1, 2, (1,), None)])]:
        w = fractions(v)
        for delta in (0, 1, 10, 40):
            parts = []
            for x, (r, h, t, node) in zip(w, rows):
                masses = [x*y for y in fractions([250+delta, 250-delta, 250, 250])]
                parts.append(polygon(masses, r, h, 3-r-h, t, node, w))
            value = group_check(8, w, parts)
            display('16 cells delta '+str(delta), value, False)
            if not delta:
                base = value
            else:
                assert value > base
    # Test every cell pair within each group, including cross-half transfers.
    w = fractions([236525, 236525, 263475, 263475])
    rows = [(1, 0, (1, 2)), (2, 0, (0, 3)), (2, 1, (0, 3)), (1, 2, (1, 2))]
    for i, (r, h, t) in enumerate(rows):
        p = F(327981 if i < 2 else 348660, 1000)
        x = w[i]
        def local(masses):
            _, z, val = polygon(masses, r, h, 3-r-h, t, P(p), w)
            for j, (_, hj, _) in enumerate(rows):
                if i != j:
                    val += 6*w[j]**2*(x**2+z[hj])/4
            return val
        base = local([x/4]*4)
        for u, v in C(D, 2):
            for step in (1, 10, 40):
                trial = [x/4]*4
                trial[u] += x*step/1000
                trial[v] -= x*step/1000
                assert local(trial) > base
    print('72 one-group transfers all lost')
    w = fractions([34831, 34135, 31034])
    parts = [polygon([w[i]/4]*4, r, h, 3-r-h, dest, node, w)
             for i, (r, h, dest, node) in enumerate([
                 (0, 1, (2,), None), (0, 2, (2,), None), (1, 0, (1, 0), P(467, 29))])]
    display('12 cells t7 control', group_check(7, w, parts))


def larger(k):
    if k == 9:
        w = fractions([1]*4)
        # Each group uses its own index as high and the next color as repeat.
        rows = [(i, [((i+1) % 4, ((i+1) % 4,), None)]*2) for i in range(4)]
    elif k == 10:
        w = fractions([19794, 20638, 20104, 20104, 19360])
        rows = [(0, [(2, (2,), None), (3, (3,), None)])]
        rows += [(i, [(0, (4,), None)]*2) for i in (1, 2, 3)]
        rows += [(0, [(1, (0,), None)]*2)]
    elif k == 11:
        w = fractions([16593, 16593, 16694, 16694, 16713, 16713])
        rule = split(286, 14, P(491, 53), P(464, 31))
        rows = [(i % 4, [(1-i % 2, (0, 2, 4) if i % 2 else (1, 3, 5), rule)]*2)
                for i in range(6)]
    else:
        assert k == 12
        w = fractions([16732, 16674, 16673, 16674, 16673, 16574])
        # In each half specify second split color and pentagon repeat.
        rows = [(0, [(2, 3), (4, 1)]), (1, [(3, 0), (3, 0)]),
                (2, [(1, 0), (3, 0)]), (3, [(1, 0), (4, 0)]),
                (4, [(1, 0), (2, 0)]), (0, [(2, 4), (4, 2)])]
        dest = (5, 4, 3, 2, 1)
    parts = []
    for x, (h, halves) in zip(w, rows):
        children = []
        for data in halves:
            if k == 12:
                s, r = data
                a, b = sorted(set(range(5))-{h, s, r})
                leaf = polygon([x/20]*5, r, a, b, (dest[r],), None, w)
                child = binary(s, x/4, x/4, leaf, leaf)
            else:
                r, t, rule = data
                a, b = sorted(set(range(4))-{h, r})
                child = polygon([x/10]*5, r, a, b, t, rule, w)
            children.append(child)
        parts.append(binary(h, x/2, x/2, *children))
    return group_check(k, w, parts)


# ----- Affine seed plus two global pair colors.
def rigid_root(x, color, target_mass):
    # Pairs within a half get 'color', across halves get the other.
    # The half rule covers 4+0 and 2+2, every mono triple has one target.
    states = set()
    for n in range(6):
        for i in range(n+1):
            if max(i, n-i) >= 4 or min(i, n-i) >= 2:
                continue
            v = set()
            if max(i, n-i) >= 2:
                v.add(color)
            if min(i, n-i):
                v.add(1-color)
            t = frozenset((color,)) if max(i, n-i) == 3 else EMPTY
            states.add((n, frozenset(v), t))
    return states, Counter({0: x*x/2, 1: x*x/2}), x**4/2 + x**3*target_mass


def expansion(k):
    if k == 9:
        seeds, raw = 1, [1000]*8+[2413]*2
    elif k == 11:
        seeds, raw = 2, [9142, 8925, 8783, 8783, 11186, 11186, 10910, 11085]*2
    else:
        assert k == 12
        seeds, raw = 2, ([951]*4+[1049]*4)*2+[2215]
    w = fractions(raw)
    n = len(w)
    planes = [[sum(1 << i for i in e) for e in C(range(8*j, 8*j+8), 4)
               if e[0]^e[1]^e[2] == e[3]] for j in range(seeds)]
    H = sum(planes, [])
    assert len(H) == 14*seeds
    def members(mask):
        return [j for j in range(n) if (mask >> j) & 1]
    def weight(mask):
        return sum(w[j] for j in members(mask))
    def cheapest(j, i):
        return min((mask for mask in planes[j] if not mask & (1 << i)), key=weight)

    total = 24*sum(prod(w[j] for j in members(e)) for e in H)
    pairs = Counter()
    # enumerate legal occupied supports, memoizing whether a mask contains a plane
    legal = bytearray([1])*(1 << n)
    for e in H:
        legal[e] = 0
    for j in range(n):
        bit = 1 << j
        for s in range(1 << n):
            if s & bit:
                legal[s] &= legal[s ^ bit]
    # State = occupied mask, active color mask, forced empty mask. Keep
    # only the largest possible size for a given triple of masks.
    dp = {(0, 0, 0): 0}
    for i, x in enumerate(w):
        if k == 9 and i >= 8:
            targets = (1 << 8, 1 << 9)
            col = 9-i
            sub, z, cost4 = rigid_root(x, col, weight(targets[col]))
        elif k == 12 and i < 16:
            targets = (1 << 16, 0)
            sub, z, cost4 = rigid_root(x, 0, w[16])
        else:
            targets = ((1 << 8, 1 << 9) if k == 9 else
                       tuple(cheapest(j, i) for j in range(2)))
            p = F(1, 2)
            if k == 11 and i % 8 < 4:
                p = F(485 if i % 8 < 2 else 484, 1000)
                if i >= 8:
                    p = 1-p
            sub, z, cost4 = random_half(x, (0, 1), (0, 1), list(map(weight, targets)), p, F())
        assert sum(z.values()) == x*x
        total += cost4+6*sum(pairs[c]*v for c, v in z.items())
        pairs.update(z)
        nxt = dp.copy()
        for b, v, t in sub:
            if not b:
                continue
            colors = sum(1 << j for j in v)
            empty = 0
            for j in t:
                assert targets[j] and not targets[j] & (1 << i)
                empty |= targets[j]
            for (used, seen, absent), a in dp.items():
                support = used | (1 << i)
                if colors & seen or (empty | absent) & support or not legal[support]:
                    continue
                key = (support, seen | colors, absent | empty)
                nxt[key] = max(nxt.get(key, 0), a+b)
        dp = nxt
    print('Affine expansion', k, 'supports', sum(legal), 'states', len(dp))
    assert max(dp.values()) == k-1
    return total


def main():
    t6, short = six()
    coefficient = circle()
    results = {6: t6, 7: coefficient/8, 8: eight()}
    controls()
    for k in range(9, 13):
        results[k] = larger(k)
    assert results[9] == F(137, 4000)
    for k in (9, 11, 12):
        display('rotated '+str(k), results[k])
        u = expansion(k)
        assert u < results[k]
        results[k] = u
    for k, u in results.items():
        display('t'+str(k), u)
        display('rescaled', u*(k-1)**3/24, False)
    # Reference witness fractions from the finite binary trees, k=9..12.
    reference = [F(741334712563, 21676871967368), F(31983671, 1351168128),
                 F(8821, 524288), F(172788388440573013, 13942570026384937088)]
    assert all(results[k] < v for k, v in enumerate(reference, 9))
    # Certify the decimal ceilings for these seven witnesses, including
    # the direct comparisons with all four printed section 9 entries.
    ceilings = {6: 153899873698, 8: 52522499400, 9: 34169330152,
                10: 23542522388, 11: 16758134707, 12: 12362203988}
    stars = [801561843, 777842495, 750634054, 728945710,
             715104118, 698255613, 685587230]
    sid = {6: 802611, 7: 778711, 8: 765046, 10: 729885}
    for k, q in results.items():
        if k != 7:
            assert ceilings[k]-1 < q*10**12 < ceilings[k]
        v = q*(k-1)**3/24
        assert stars[k-6]-1 < v*10**9 < stars[k-6]
        if k in sid:
            assert v < F(sid[k], 10**6)
    return results, short, coefficient, reference


if __name__ == '__main__':
    main()
