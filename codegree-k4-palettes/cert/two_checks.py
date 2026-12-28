"""Exact checks for Section 3, including the four-color threshold table."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

half = F(1, 2)
bits = range(2)
atoms = range(3)


def cross(a, b):
    return set(product(a, b))


def transpose(r):
    return {(y, x) for x, y in r}


def compatible(r, s):
    return not any((x, z) in s and (y, w) in s for x, y in r for z, w in r)


def triangle(r, s, t):
    return any((x, z) in s for x, y in r for u, z in t if y == u)


def area(r, p):
    return sum((p[i] * p[j] for i, j in r), F(0))


def distribution(*weights):
    assert min(weights) > 0
    return tuple(F(v, sum(weights)) for v in weights)


def block_table(r, p, a, b):
    blocks = [cross(i, j) for i, j in product((a, b), repeat=2)]
    return tuple(area(r & u, p) / area(u, p) for u in blocks)


def source(r, s):
    tails = {x for x, y in r & s}
    assert all(y not in tails for x, y in r & s)
    return tails


def binary():
    masks = [{e for i, e in enumerate(product(bits, repeat=2)) if m >> i & 1}
             for m in range(16)]
    star = masks[7]
    arrows = masks[6]
    for r, s in product(masks, repeat=2):
        if compatible(r, s):
            assert not r & s & {(0, 0), (1, 1)}
            if r == star:
                assert (0, 0) not in s and len(s & arrows) <= 1
            if r & s:
                assert len(source(r, s)) == 1
    for r in masks[:8]:
        count = sum((a, b) in r for a, b, c in permutations((0, 0, 1)))
        assert F(count, 2) - 2 == len(r) - 2
    for triple in product(masks[:8], repeat=3):
        if not triangle(*triple):
            assert sum(map(len, triple)) <= 6
            assert star not in triple or min(map(len, triple)) <= 1
            assert triple.count(star) < 2 or set() in triple
    # Exact interpolation. Degrees at most four in y and two in u.
    for y, u in product(map(F, range(5)), map(F, range(3))):
        x = 1 - y
        assert 1 - 4*x*y == (x-y)**2
        assert 2*x*x + 2*x*(y-x) == 2*x*y
        assert y*y*(half+u) + x*y - half == y*y*u - x*x/2
        assert 2*u*u*y**4 - 4*x*x*(y*y*u-x*x/2) == 2*(u*y*y-x*x)**2
    assert F(18, 7)/4 == F(9, 14) and F(9, 14)*half**2 == F(9, 56) < F(4, 9)
    print("PASS two colors, 256 mask pairs and 512 ordered triples")


def reversal_example():
    omega = range(4)
    p = distribution(11, 3, 3, 3)
    s = cross([0], omega)
    h = cross(omega, omega) - {(0, 0)}
    i = cross([1, 3], [2])
    j = transpose(i)
    assert all(compatible(m, s) for m in (h, i, j))
    assert area(h, p) == F(279, 400) > area(s, p) == F(11, 20) > half
    assert area(i, p) == area(j, p) == F(9, 200)
    masks = dict(H=h, I=i, J=j)
    forced = {''.join(o) for o in permutations(masks)
              if triangle(*(masks[k] for k in o))}
    assert forced == {'IHJ', 'JHI'}
    a, b, c = 'HIJ'
    assert {a+b+c, a+c+b, b+c+a, c+b+a} == {''.join(o) for o in permutations(masks)} - forced
    print("PASS four colors, forced reversals IHJ and JHI reduce four to three")


def local_bounds():
    # A labeled order set permits the opposite-edge assignment exactly
    # when it exceeds four orders or consists of four omitting reversals.
    orders = list(permutations(atoms))
    for m in range(64):
        placed = {o for i, o in enumerate(orders) if m >> i & 1}
        forbidden = set(orders) - placed
        realized = any({(a,b,c), (a,c,b), (b,c,a), (c,b,a)} <= placed
                       for a, b, c in orders)
        assert realized == (len(placed) > 4 or
                            (len(placed) == 4 and len({o[1] for o in forbidden}) == 1))

    # Interpolate in each variable, with one more point than the degree.
    for a, t, x, lam in product(map(F, bits), repeat=4):
        conditional = a - lam*(x-t)/6
        assert 6*conditional == 6*(a+lam*t/2) - lam*(x+2*t)
    for r, z in product((F(0), half, F(1)), repeat=2):
        assert 4*(1-(2-r)*(1-z)/4)**2 - 1 - r*(1+2*z) == (
            r*r/4 + (2-2*r-r*r/2)*z + (1-r/2)**2*z*z)
        assert 3*((3+z)/4)**2 - 1 - F(5,8)*(1+2*z) == (
            F(3,16)*(z-F(1,3))**2 + F(1,24))
        for x, k in product(map(F, bits), range(1,5)):
            assert (2-r)*(z-x)+k*x == (2-r)*(z+(F(k,2)-1)*x)+k*r*x/2
            for c in (F(1), F(3,2)):
                assert 2-c*r-4*x == 4*(half-x-r)+(4-c)*r
            assert 4*(2-3*r/2)-18*x == (16-12*r-36*x)/2
    assert 2-2*F(3,4)-F(3,4)**2/2 > 0
    assert F(3,2)*F(5,12) == F(5,8) and F(3,2)**-2 == F(4,9)

    # Read the same data as the simplex program. The first threshold
    # matters both to clipping and to the shortcut for nonpositive masks.
    rows = [line for line in Path(__file__).with_name("c4_thresholds.inc").read_text().splitlines()
            if line.startswith("ROW(")]
    params = [(F(17,16), F(5,8)), (F(4,5), F(11,40)), (F(9,8), F(5,8))]
    assert len(rows) == len(params)
    for i, (line, (alpha, beta)) in enumerate(zip(rows, params), 2):
        row = list(map(int, line[4:-1].split(",")))
        idx, cap, first, den = row[:4]
        assert len(row) == 13 and idx == i and first == (2 if i == 3 else 1)
        assert min(cap, den, row[8]) > 0
        h = F(1, cap)
        mins = [F(v, den) for v in row[4:8]]
        sums = [F(v, row[8]) for v in row[9:]]
        f = mins[-1]

        def bound(v, w):
            return 3-h-alpha*(v+w)-beta*v*w

        assert alpha >= h and beta >= 0 and f < 0 and alpha+beta*f >= 0
        assert bound(f, 1) >= 4 and bound(1, 1) >= first-1
        assert first > 1 or mins[0] >= 0
        for k, (m, s) in enumerate(zip(mins, sums), 1):
            assert f <= m <= 1 and f <= s/2 <= 1
            assert bound(m, 1) >= k and bound(s/2, s/2) >= k
    print("PASS permutation cap, stationarity and five local bounds")


def family():
    # Only the first two slots are tested. The six bits label pairs
    # 12,13,14,23,24,34 in this order.
    for a, b, c, d, e, f in product(bits, repeat=6):
        assert not (a != b and a != c and b != c and d != e)
    for n in (2, 3, 4):
        omega = set(range(n))
        y = {0}
        p = distribution(5, *{2: (3,), 3: (1,2), 4: (1,1,1)}[n])
        rules = [cross(y, omega), cross(omega-y, y)]
        s = cross(omega, omega) - cross(y, y)
        assert all(compatible(r, s) for r in rules)
        assert all(triangle(r, r, r) for r in (rules[0], s))
        assert not any(triangle(rules[i], rules[j], rules[k])
                       for i, j, k in product(bits, repeat=3) if i != j)
        f = F(43, 50)
        a = 2*f*(1-f)
        t = f*area(rules[0], p) + (1-f)*area(rules[1], p)
        assert (a, t, area(s, p)) == (F(301,1250), F(73,128), F(39,64))
        assert (t-half)*(area(s,p)-half)/((half-a)*half) == F(4375,73728)

    def cubic(y):
        return 4*y**3-6*y*y-y+2

    # The cleared gap has degrees (6,2) at most. The derivative
    # numerator has degree at most seven.
    for y in map(F, range(8)):
        x = 1-y
        num = (1-2*y*y)*y**4
        den = 4*x*x
        assert (4*y**3-12*y**5)*den+8*x*num == 8*x*y**3*cubic(y)
        for u in map(F, range(3)):
            f = half + u
            t = y*f+x*y*(1-f)
            assert half-2*f*(1-f) == 2*u*u
            assert t-half == y*y*u-x*x/2
            assert num*u*u-den*(half-y*y)*(t-half) == (1-2*y*y)*(y*y*u-x*x)**2
    lo, hi = F("0.6270508441825"), F("0.6270508441826")
    assert half < lo < hi and hi*hi < half and 2*(1-lo)**2 < lo*lo
    assert cubic(lo) > 0 > cubic(hi)
    assert (1-2*hi**2)*lo**4/(4*(1-lo)**2) > F("0.059358437807")
    assert (1-2*lo**2)*hi**4/(4*(1-hi)**2) < F("0.059358437809")
    print("PASS two-type optimum and rational example 4375/73728")


def obstructions():
    omega = set(atoms)
    a, b, c = {0}, {1}, {2}
    y = b | c
    s = cross(omega, omega) - cross(y, y)
    p = distribution(300, 434, 266)
    h = cross(a | b, y)
    i = cross(a, y) | cross(y, b)
    j = cross(y, omega) - cross(b, b)
    assert all(compatible(r, s) for r in (h, i, j))
    assert [area(r, p) for r in (s, h, i, j)] == list(map(F, (".51", ".5138", ".5138", ".511644")))
    assert source(h, s) == a and source(j, s) == y
    assert block_table(h, p, a, y) == block_table(i, p, a, y) == (0, 1, 0, F(31,50))
    assert [o for o in permutations((h,i,j)) if not triangle(*o)] == [(h,j,i)]
    x, v, w, sy = [2*area(r, p)-1 for r in (h,i,j,s)]
    assert min(x, sy) > 0 and max(v,w) <= x
    assert (2-sy)*(min(v,w)-x)+x == F(".01906224")
    assert (2-F(3,2)*sy)*(min(v,w)-x)+x == F(".01910536")

    h, i = cross(y, omega), cross(a, y)
    assert compatible(h, s) and compatible(i, s)
    assert [o for o in permutations((h,i,h)) if triangle(*o)] == [(h,h,i)]*2
    x, v = [2*area(r,p)-1 for r in (h,i)]
    assert x > 0 and v < x and 3*v+9*x == F("1.86")

    p = distribution(20, 29, 51)
    s = cross(omega, c)
    h = cross(a, c) | cross(omega, a | b)
    r = cross(omega, omega) - cross(c, c) - cross(a, b) - cross(b, a)
    assert compatible(h, s) and compatible(r, s) and source(h, s) == a
    assert min(area(f, p) for f in (h, r, s)) > half
    assert block_table(r, p, a, y) == (1, F(51,80), F(51,80), F(3799,6400))

    p = distribution(3, 27, 70)
    s = cross(omega, omega) - cross(c, c)
    h = cross(a | c, c)
    rules = [h, transpose(h)]
    assert all(compatible(r, s) and area(r, p) == F(".511") for r in rules)
    assert area(s, p) == F(".51") and h & s == h & transpose(s) == cross(a, c)
    assert all(triangle(*o) for o in product(rules, repeat=3))
    tables = [block_table(r, p, a, y) for r in rules]
    u = F(70, 97)
    assert tables == [(0,u,0,u*u), (0,0,u,u*u)]
    worst = max(r[2*i+j]+s1[2*i+k]+t[2*j+k]
                for r, s1, t in product(tables, repeat=3)
                for i, j, k in product(bits, repeat=3))
    assert worst == 2*u+u*u == F(18480,9409) < 2

    p = distribution(30, 35, 35)
    s = cross(omega, omega) - cross(y, y)
    h, l = cross(y, omega), cross(a, y) | cross(b, c)
    assert all(compatible(r, s) for r in (h,l))
    t = (area(h,p)+area(l,p))/2
    assert t == F(".51625") and area(s,p) == F(".51")
    assert (t-half)*(area(s,p)-half) == F(13,80000)
    assert [o for o in product((h,l), repeat=3) if not triangle(*o)] == [(l,h,l)]
    assert [sum(not triangle(*o) for o in permutations((h,i,j)))
            for i,j in product((h,l), repeat=2)] == [0,0,0,2]
    # Six labeled permutations, two equally likely masks and three slots.
    scores = [F(sum((x,z) in r for x,z,w in permutations(word) for r in (h,l)), 4)
              for word in combinations_with_replacement(atoms, 3)]
    assert len(scores) == 10 and max(scores) == 2
    print("PASS separate test failures, fixed source cuts and exchangeable triples")


if __name__ == "__main__":
    binary()
    reversal_example()
    local_bounds()
    family()
    obstructions()
