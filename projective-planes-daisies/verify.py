"""Exact checks for the paper on partite links and generalized daisies.

Requires Python 3.8+ (math.isqrt) and the standard library. The algebra is
over Q, with sparse polynomials for identities and fractions for endpoints.
Checks raise explicitly even when Python optimization is enabled.
"""

import ast
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt


def check(ok, label):
    if not ok:
        raise AssertionError(label)


# Sparse polynomials in single-letter indeterminates. A sorted string is
# a monomial, e.g. "aah" for a^2 h. The empty string represents 1.
def add(p, q):
    out = p.copy()
    for m, c in q.items():
        out[m] = out.get(m, 0) + c
    return {m: c for m, c in out.items() if c}


def mul(p, q):
    out = {}
    for i, x in p.items():
        for j, y in q.items():
            m = "".join(sorted(i + j))
            out[m] = out.get(m, 0) + x * y
    return {m: c for m, c in out.items() if c}


class Rat:
    """Unreduced quotient of polynomial dictionaries. Compare by cross product."""

    def __init__(self, num, den=None):
        self.num = num
        self.den = {"": 1} if den is None else den
        if not self.den:
            raise ZeroDivisionError("zero polynomial denominator")

    def __add__(self, other):
        b = rat(other)
        if self.den == b.den:
            return Rat(add(self.num, b.num), self.den)
        return Rat(add(mul(self.num, b.den), mul(b.num, self.den)),
                   mul(self.den, b.den))

    __radd__ = __add__

    def __neg__(self):
        return Rat({m: -c for m, c in self.num.items()}, self.den)

    def __sub__(self, other):
        return self + (-rat(other))

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        b = rat(other)
        return Rat(mul(self.num, b.num), mul(self.den, b.den))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = rat(other)
        return self * Rat(b.den, b.num)

    def __rtruediv__(self, other):
        return rat(other).__truediv__(self)

    def __pow__(self, exponent):
        check(type(exponent) is int and exponent >= 0, "polynomial power")
        result = rat(1)
        for _ in range(exponent):
            result = result * self
        return result

    def __eq__(self, other):
        b = rat(other)
        return mul(self.num, b.den) == mul(b.num, self.den)


def rat(x):
    if isinstance(x, Rat):
        return x
    check(type(x) in (int, F), "inexact coefficient")
    return Rat({"": x} if x else {})


def var(name):
    check(len(name) == 1 and name.isalpha(), "variable name")
    return Rat({name: 1})


def positive(poly, coeffs, label):
    """Prove equality to the full dense polynomial, then test every coefficient."""
    witness = Rat({"s" * i: c for i, c in enumerate(coeffs)})
    check(poly == witness, label + " polynomial identity")
    check(coeffs and all(type(c) is int and c > 0 for c in coeffs),
          label + " strictly positive shifted coefficients")


def exact(x):
    """Promote integer function arguments before any division."""
    if type(x) is int:
        return F(x)
    check(type(x) in (F, Rat), "exact parameter required")
    return x


def div(numerator, denominator):
    """All true division goes through exact operands, including integer pairs."""
    return exact(numerator) / exact(denominator)


def arithmetic_audit():
    """Reject inexact literals and division outside the checked helper."""
    root = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    sites = []
    for node in ast.walk(root):
        if isinstance(node, ast.Constant):
            check(type(node.value) not in (float, complex), "inexact literal")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            check(node.func.id not in ("float", "complex"), "inexact constructor")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            sites.append(node)
        if isinstance(node, ast.AugAssign):
            check(not isinstance(node.op, ast.Div), "unchecked division assignment")
    expected = ast.parse("exact(numerator) / exact(denominator)", mode="eval").body
    check(len(sites) == 1 and ast.dump(sites[0]) == ast.dump(expected),
          "true division requires exact operands")
    check(div(1, 3) == F(1, 3), "integer promotion")
    print("   PASS  AST audit, no inexact literals, one checked division site")


def quadratic(t):
    t = exact(t)
    a = div(1, t)
    x = div(t + 13, 2) - a + div(a**2, 2) + div(4, t - 1)
    y = div(6*t - 9, 8) + (1-a)*(4-div(a, 2)) - div(4, (t-1)**2)
    return x, y


def remainder(t):
    t = exact(t)
    return (div(t, 4) + F(101, 8) + div(51, 4*t) - div(19, 4*t**2)
            - div(36, t-1) + div(4, (t-1)**2))


def theorem_d():
    a, t, g, s = map(var, "atgs")
    check((3-4*a)**2 - 16*(1-a)*(F(1, 2)-a) == 1, "D radical")
    check(3 - 4*F(1, 3) > 0 and F(1, 2) > F(1, 3), "D radical signs")
    check(1 - F(1, 3) - F(4, 9) > 0, "D (26) squaring")
    a = div(1, t)
    d = a*g
    lower = div((1-a-2*d)**2, (t-1)**2)
    upper = (div(d, 2) + 6*a*d + div((1-a)*(a*(1-a-d)*d + 8*d**2), 2)
             + div((6-9*a)*d**2, 8*a))
    x, y = quadratic(t)
    check(div(upper-lower, a**2) == x*g + y*g**2 - 1, "D quadratic")
    check(F(13, 2) > F(1, 3) and F(6*3-9, 8) > F(4, (3-1)**2),
          "D X > t/2, Y > 0")
    # Clear the denominator in the root formula, leaving the defining
    # relation for the positive square root as a polynomial factor.
    z = var("z")
    root = div(2, x+z)
    check((x+z)**2*(1-x*root-y*root**2) == z**2-(x**2+4*y), "D root")
    g0 = div(2, t+17)
    check(div(1-x*g0-y*g0**2, g0**2) == remainder(t), "D substitution")
    check(remainder(F(3)) == F(7, 72) > 0, "D R(3)")
    T = 4+s
    positive(8*T**2*(T-1)**2*remainder(T),
             [5714, 10474, 6139, 1486, 137, 2], "D R(4+s)")
    T = 3+s
    positive(12*T**2*(T+17)*(div(2, T*(T+17))-div(1, 12*T**2)),
             [52, 23], "D strict improvement")
    crossover()
    print("D  PASS  (29), (30), Hou et al., Table 5, first strict improvements vs Luo"
          " at t=16 (r=3), 18 (all r >= 4), 17 (rational, r=3)")


def luo(r, q):
    q = exact(q)
    return div((q-1)*q**(r-1), q**r-1)


def crossover():
    # Positive coefficients prove the signs beyond the two thresholds.
    s = var("s")
    data = (
        (3, 16, [3355328, 4909628, 1358001, 164132, 10165, 318, 4]),
        (4, 18, [5533168, 8205456, 2069977, 225856, 12589, 354, 4]),
    )
    for r, first, coeffs in data:
        t = first+s
        q = t-1
        d = q**2+(4-r)*q+1
        x, y = quadratic(t)
        check(q-t*luo(r, q) == div(q, d), f"D g_{r}")
        positive(8*t**2*(d**2-x*q*d-y*q**2), coeffs, f"D r={r} crossover")
    t = 17+s
    q = t-1
    gap = div(2, t+17)-(q-t*luo(3, q))
    positive((t+17)*(q*q+q+1)*gap, [2, 16, 1], "D rational crossover")

    # For every r >= 4, U(r,q) decreases to 1-1/q. The r=4
    # comparisons below exclude all earlier t. At t >= 18 prove
    # that the positive root in g=td exceeds 1/q, uniformly in r.
    t = 18+s
    q = t-1
    x, y = quadratic(t)
    xcap, ycap = div(t, 2)+7, div(3*t, 4)+3
    check(xcap-x == F(1, 2)-div(4, q)+div(2*t-1, 2*t**2)
          and F(1, 2) > F(4, 17), "D X < t/2 + 7")
    check(ycap-y == F(1, 8)+div(9*t-1, 2*t**2)+div(4, q**2),
          "D Y < 3t/4 + 3")
    positive(4*(q**2-xcap*q-ycap), [2, 35, 2], "D uniform lower bound")
    check(q**2*(1-div(x, q)-div(y, q**2)) == q**2-x*q-y,
          "D root comparison at 1/q")
    check(1-div(1, t)-div(1, t*q) == 1-div(1, q), "D density at 1/q")
    # z=q^r. Positivity of both differences follows from q>=2, z>1.
    q, z = map(var, "qz")
    limit = 1-div(1, q)
    bound = div(limit*z, z-1)
    check(bound == div((q-1)*z, q*(z-1)) and bound-limit == div(limit, z-1) and
          bound-div(limit*q*z, q*z-1) == div(limit*z*(q-1), (z-1)*(q*z-1)),
          "D U(r,q) lower endpoint and monotonicity")
    for n, target in ((17, -F(2647, 1088)), (18, F(43735, 6936))):
        x, y = quadratic(n)
        check((n-1)**2-x*(n-1)-y == target and (target > 0) == (n == 18),
              f"D uniform crossover residual t={n}")

    # Table 5 in units of 10^-7, rounded toward +infinity.
    rows = {
        3:  (6333018, 6333334, 5714286, 5333334),
        4:  (7251152, 7261905, 6923077, 6750000),
        15: (9289282, 9291667, 9289100, 9285957),
        16: (9335035, 9337122, 9336100, 9333518),
        17: (9375327, 9377163, 9377290, 9375144),
        18: (9411076, 9412699, 9413681, 9411878),
        20: (9471689, 9472973, 9475066, 9473757),
        31: (9663528, 9663979, 9667025, 9666679),
    }
    reported = {3: F(".50409"), 4: F(".64475")}
    unit = F(1, 10**7)
    for n in range(3, 32):
        x, y = quadratic(n)
        rational = 1-F(1, n)-F(2, n*(n+17))
        u3, u4 = luo(3, n-1), luo(4, n-1)

        def residual(bound):
            g = n-1-n*bound
            check(min(x, y, g) > 0, "D root signs")
            return 1-x*g-y*g**2

        for r, first, _ in data:
            result = residual(luo(r, n-1))
            check(result != 0 and (result > 0) == (n >= first),
                  f"D strict quadratic comparison r={r}, t={n}")
        check(u3 != rational and (rational < u3) == (n >= 17),
              f"D strict rational comparison t={n}")
        if n in reported:
            check(reported[n] < u3 and residual(u3) < 0, "D reported bounds")
        if n in rows:
            top = rows[n][0]*unit
            check(residual(top-unit) < 0 <= residual(top), f"D root rounding t={n}")
            for val, num in zip((rational, u3, u4), rows[n][1:]):
                check((num-1)*unit < val <= num*unit, f"D rational rounding t={n}")


def stars(a):
    a = exact(a)
    k = 1-a+a**2
    h0 = div(a**2, k)
    u0 = 1-h0
    return k, h0, u0, (1-a)*u0, div((1-a)**2, 1-a+2*a**2)


def pairing_algebra(q, c, n, R, S, T):
    """R, S, T denote center averages. Compare slacks before and after (F)."""
    cs = div(q**2, q**2+q+1)
    P = 1-div(1, q)
    check(F(1, 3)+div(2+div(2, q), 6*q) == div(1, 3*cs),
          "C pairing coefficient")
    p, h, p2 = map(var, "phb")
    check(div(1-p+h, 2)-div(2-p, 2*q) == div(q-2-(q-1)*p+q*h, 2*q),
          "C common nonneighbor reduction")
    check(div(1+div(2-p, 2*q)+div(2-p2, 2*q), 3) ==
          div(1, 3*cs)+div(2*P-p-p2, 6*q), "C two retained deficits")
    ne = div(n**4*R, 6)
    sum_d2 = div(n**4*(S+c*R), 2)
    slack = ne-div(sum_d2, 3*cs)-div(n**4*T, 6*q)
    check(div(6*cs*slack, n**4) == (cs-c)*R-S-div(cs*T, q),
          "C (F) exact normalization")


def labeled_links():
    """Test (I) on all graphs and (T) on all admissible whole links G."""
    totals, whole, restricted = Counter(), Counter(), Counter()
    for size in range(1, 6):
        U = set(range(size))
        pairs = list(combinations(range(size), 2))
        for mask in range(1 << len(pairs)):
            totals[size] += 1
            W = [set() for _ in U]
            for i, (y, z) in enumerate(pairs):
                if mask & (1 << i):
                    W[y].add(z)
                    W[z].add(y)
            deg = list(map(len, W))
            d = min(deg)
            # Count each crossing edge once in A x B. The outer pair y,z
            # is ordered and includes z=y. No factors of n are hidden here.
            inside = [sum(len(W[v] & group) for v in group) for group in W]
            nonedges = []
            for y in U:
                by = 0
                for z in U-W[y]:
                    A, B = W[y] & W[z], W[y] - W[z]
                    edges = sum(len(W[w] & B) for w in A)
                    check(not A & B and edges == sum(len(W[v] & A) for v in B),
                          "C orientation of a crossing edge")
                    nonedges.append((y, len(A), len(B), edges))
                    by += len(B)
                check(by == deg[y]*(size-deg[y])-sum(deg[v] for v in W[y])+inside[y],
                      "C (I) nonneighbors for a fixed y")
            # Independently count the same quadruples by their vertex w.
            triples = [sum(z not in W[y] and v not in W[z] and v in W[y]
                           for y, z, v in product(group, repeat=3)) for group in W]
            crossing = sum(row[3] for row in nonedges)
            check(crossing == sum(triples), "C reindex triples spanning one edge")
            clique = max(k for k in range(1, size+1)
                         if any(all(v in W[u] for u, v in combinations(K, 2))
                                for K in combinations(U, k)))
            for q in (2, 3, 4):
                # tau[y] is q*n^2 times the ambient restricted deficit.
                tau = [(q-1)*deg[y]**2-q*inside[y] for y in U]
                if clique <= q:
                    restricted[q] += 1
                if clique <= q+1:
                    whole[q] += 1
                    check(min(tau) >= 0, "C restricted Turan")
                    for y, a, b, edges in nonedges:
                        check(a >= 2*d-size and 2*q*edges >= 2*(q-1)*a*b-tau[y],
                              "C (T) crossing lower bound")
                    check(all(q*triples[w] <= 5*tau[w]*deg[w] for w in U),
                          "C (T) one-edge triples at fixed w")
                for n in (size, size+1):
                    u, c = F(size, n), F(d, n)
                    kappa = F(q+1, q)
                    R = F(sum(deg), n**2)
                    moment = F(sum(r*r for r in deg), n**3)
                    S = F(sum(r*(r-d) for r in deg), n**3)
                    B = F(sum(row[2] for row in nonedges), n**3)
                    T = F(sum(tau), q*n**3)
                    check(B+T == u*R-kappa*moment and
                          (u-kappa*c)*R == B+T+kappa*S, "C (I) both identities")
                    # G is K_(q+2)-free, so each G[W_w] is K_(q+1)-free.
                    # This includes every K_(q+1)-free G as a subfamily.
                    if clique > q+1:
                        continue
                    mass = F(crossing, n**4)
                    cost = F(sum(tau[y]*(size-deg[y]) for y in U), 2*q*n**4)
                    lhs = F(q-1, q)*(2*c-1)*B
                    check(mass <= 5*T and 2*cost <= T, "C integrated triple bound")
                    check(lhs <= mass+cost <= F(11, 2)*T, "C (T) 11/2 transfer")
                    p = div(u**2, kappa)-R
                    check(R >= c*u >= c*c and u >= kappa*c and
                          0 <= p <= div(u*(u-kappa*c), kappa), "C pointwise link bounds")
    check([totals[i] for i in range(1, 6)] == [1, 2, 8, 64, 1024]
          and sum(totals.values()) == 1099, "C all labeled graphs through order five")
    check(whole == {2: 1032, 3: 1098, 4: 1099} and
          restricted == {2: 439, 3: 1032, 4: 1098}, "C clique filters")
    print("   PASS  (I) 1,099 graphs, q=2,3,4, (T) 5 and 11/2 on"
          " 1032/1098/1099 whole links, including 439/1032/1098 K_(q+1)-free graphs")


def check_pairing(n, edges, orders):
    """Count ordered completion pairs including the diagonal, with unit weights."""
    V = range(n)
    single = sum(sum(e <= X for e in edges) == 1
                 for X in map(frozenset, combinations(V, 4)))
    degrees, links = [], []
    pairing = F(0)
    for x, y in combinations(V, 2):
        W = {z for z in V if frozenset((x, y, z)) in edges}
        if not W:
            continue
        degrees.append(len(W))
        indicators = [(int(frozenset((x, u, v)) in edges),
                       int(frozenset((y, u, v)) in edges))
                      for u, v in product(W, repeat=2)]
        pairing += sum(F(1, 1+i+j) for i, j in indicators)
        links.extend((len(W), sum(row[k] for row in indicators)) for k in (0, 1))
    check(pairing == n*len(edges)-single, "C Luo Lemma 1 exact correction")
    if not degrees:
        return {}
    dmin = min(degrees)
    c = F(dmin, n)
    R = F(6*len(edges), n**3)
    S = F(2*sum(d*(d-dmin) for d in degrees), n**4)
    results = {}
    for q in orders:
        if any(all(frozenset((x, u, v)) in edges for u, v in combinations(K, 2))
               for x in V for K in combinations(set(V)-{x}, q+2)):
            continue
        cs = luo(3, q)
        T = F(sum((q-1)*d*d-q*e2 for d, e2 in links), q*n**4)
        slack = (cs-c)*R-S-div(cs*T, q)
        check(T >= 0 and slack >= 0, "C (F) finite 3-graph")
        results[q] = c, S, T, slack
    return results


def pairing_counts():
    checked = 0
    for n in (3, 4, 5):
        triples = list(map(frozenset, combinations(range(n), 3)))
        for mask in range(1 << len(triples)):
            edges = {e for i, e in enumerate(triples) if mask & (1 << i)}
            check_pairing(n, edges, (2, 3, 4))
            checked += 1
    check(checked == 1042, "C all labeled 3-graphs of orders three to five")

    # Small orders miss the c > 1/2 regime at q=2. Use three copies of
    # each nonzero vector in F_2^3, then uncover a single cross-class pair.
    V = range(21)
    label = [i+1 for i in range(7) for _ in range(3)]
    edges = {frozenset((x, y, z)) for x, y, z in combinations(V, 3)
             if len({label[x], label[y], label[z]}) == 3
             and label[x] ^ label[y] ^ label[z]}
    check(check_pairing(21, edges, (2,))[2] == (F(4, 7), 0, 0, 0),
          "C (F) Fano equality")
    perturbed = {e for e in edges if not {0, 3} <= e}
    c, S, T, slack = check_pairing(21, perturbed, (2,))[2]
    check(c == F(11, 21) > F(1, 2) and min(S, T, slack) > 0,
          "C (F) perturbed Fano blow-up")


def theorem_c():
    q, c, n, R, S, T = map(var, "qcnrst")
    pairing_algebra(q, c, n, R, S, T)
    for order, lower, mass in product((2, 3, 4, 6, 33), (F(1, 3), F(4, 7)), (0, F(5, 9))):
        pairing_algebra(order, lower, 11, F(2, 3), mass, F(1, 17))
    t = q+1
    s = q**2+q+1
    _, ht, ut, ct, rt = stars(div(1, t))
    check(ht == div(1, s) and div(ut, t) == div(q, s) and ct == div(q**2, s) == luo(3, q)
          and rt == div(q**2, s+1), "C conversion and plane masses")
    check(s-1 == t*q and s-3*q == (q-1)**2 and (2-1)**2 > 0,
          "C incidence and fourth point for q >= 2")
    check(rt == div((s-1)*q**2+rt, s**2), "C recursive density fixed point")
    _, _, us, cs, _ = stars(F(1, 3))
    kappa = div(1, 1-F(1, 3))
    check((cs, 2*cs-1, kappa, us, div(us, 3)) ==
          (F(4, 7), F(1, 7), F(3, 2), F(6, 7), F(2, 7)) and kappa*cs == us,
          "C finite equality q=2")
    check(stars(F(1, 7))[3] == F(36, 43) and
          all(i*i+j*j != 6 for i, j in product(range(isqrt(6)+1), repeat=2)),
          "C order six and sum of squares")
    check(stars(F(1, 34))[4] == F(33**2, 33**2+33+2) == F(1089, 1124)
          and 33 % 4 == 1 and 33 % 3 == 0 and 33 % 9 == 6
          and 36 % 4 == 36 % 9 == 0, "C order 33 and progression")
    check(all((i*i+j*j) % 3 != 0 or i == j == 0 for i, j in product(range(3), repeat=2)),
          "C sum of squares divisible by three")
    # For an ordered normal pair, C implies membership in U_x.
    # The diagonal z=y is included (A_yz=C=1).
    for axz, ayz, same in product((0, 1), repeat=3):
        if same and axz:
            continue
        check(ayz*(1-same) == ayz*axz+ayz*(1-axz)*(1-same),
              "C disjoint union L+D")
    pairing_counts()
    cyclic_sharpness()
    print("C  PASS  symbolic pairing and (F), 1,042 labeled 3-graphs,"
          " finite q=2, Fano perturbation, 9 cyclic-deletion examples,"
          " recursion, Bruck-Ryser q=6,33")
    labeled_links()


def cyclic_sharpness():
    """Verify the cyclic-deletion linear-stability sharpness examples."""
    for q in (2, 3, 5):
        points = [(1, a, c) for a, c in product(range(q), repeat=2)]
        points += [(0, 1, c) for c in range(q)] + [(0, 0, 1)]
        s = len(points)
        noncol = [
            (i, j, k)
            for i, j, k in combinations(range(s), 3)
            if (points[i][0]*(points[j][1]*points[k][2]-points[j][2]*points[k][1])
                + points[i][1]*(points[j][2]*points[k][0]-points[j][0]*points[k][2])
                + points[i][2]*(points[j][0]*points[k][1]-points[j][1]*points[k][0])) % q
        ]
        for b in (2, 3, 5):
            n = s*b
            deg = Counter()
            kept = removed = 0
            for i, j, k in noncol:
                for x, y, z in product(range(b), repeat=3):
                    if (x+y+z) % b == 0:
                        removed += 1
                    else:
                        kept += 1
                        deg.update(combinations((i*b+x, j*b+y, k*b+z), 2))
            check(len(deg) == s*(s-1)//2 * b*b, "C cyclic covered pair count")
            check(set(deg.values()) == {q*q*(b-1)}, "C cyclic positive codegrees")
            eps = F(q*q, s) - F(min(deg.values()), n)
            target = s*(s-1)*q*q*b**3 // 6
            check(eps == F(q*q, n), "C cyclic deficit")
            check(removed == target - kept and removed*b == target, "C cyclic edge count")
            check(F(removed) == F(s-1, 6*s)*eps*n**3, "C cyclic edit formula")


def prime(q):
    return q >= 2 and all(q % i != 0 for i in range(2, isqrt(q)+1))


def plane(q):
    check(prime(q), "prime field")

    def normalize(vector):
        first = next(c for c in vector if c)
        inv = pow(first, q-2, q)
        return tuple(c*inv % q for c in vector)

    points = sorted({normalize(v) for v in product(range(q), repeat=3) if any(v)})
    n = q**2+q+1
    ids = range(n)
    check(len(points) == n, "projective points")
    lines = [frozenset(i for i, (x, y, z) in enumerate(points)
                       if (a*x+b*y+c*z) % q == 0) for a, b, c in points]
    check(len(set(lines)) == n and all(len(line) == q+1 for line in lines),
          "projective lines")
    check(all(len(left & right) == 1 for left, right in combinations(lines, 2)),
          "unique intersection of lines")
    pair_line = {}
    for j, line in enumerate(lines):
        for pair in combinations(sorted(line), 2):
            check(pair not in pair_line, "line uniqueness")
            pair_line[pair] = j
    check(set(pair_line) == set(combinations(ids, 2)), "line existence")

    # Build the hypergraph independently of the line table by determinants.
    links = [set() for _ in ids]
    degree = dict.fromkeys(pair_line, 0)
    edges = 0
    for i, j, k in combinations(ids, 3):
        a, b, c = points[i]
        d, e, f = points[j]
        g, h, l = points[k]
        det = a*(e*l-f*h) - b*(d*l-f*g) + c*(d*h-e*g)
        if det % q:
            edges += 1
            for center, x, y in ((i, j, k), (j, i, k), (k, i, j)):
                links[center].add((x, y))
                degree[x, y] += 1
    for i in ids:
        color = {j: pair_line[min(i, j), max(i, j)] for j in ids if i != j}
        check(len(set(color.values())) == q+1, "number of link colors")
        # This proper coloring of every link rules out K_(q+2), hence the daisy.
        check(links[i] == {(j, k) for j, k in combinations(color, 2)
                           if color[j] != color[k]}, "complete partite link")
    check(set(degree.values()) == {q**2}, "all pair codegrees")
    check(6*edges == n*(n-1)*q**2, "edge count")
    t = q+1
    codegree = F(min(degree.values()), n)
    base = F(6*edges, n**3)
    recursive = div(base, 1-F(1, n**2))
    check(codegree == F(q**2, n) == F((t-1)**2, t*t-t+1), "plane codegree")
    check(recursive == base + div(recursive, n**2) and
          recursive == F(q**2, n+1) == F((t-1)**2, t*t-t+2), "plane recursion")
    print(f"   PASS  PG(2,{q})  points={n}  edges={edges}  "
          f"codegree={codegree}  recursive={recursive}")


def density_identities():
    a, h, t, g, w = map(var, "ahtgw")
    k, h0, u0, _, rho = stars(a)
    u = 1-h
    lam = div(2*a**2, 1-a)
    check(1-a-rho == div(2*a**2*(1-a), 1-a+2*a**2), "A deficit")
    check(div(2*(1-div(1, t))*u, (t-1)**2) == div(2*u, t*(t-1)), "A tangent")
    check(div(2*(div(1, t))**2, 1-div(1, t)) == div(2, t*(t-1)), "A lambda")
    check(rho == div((1-a)*u0, 1+h0) and 1-a+rho == div(2*(1-a), 1+h0),
          "A density factors")
    check((1-a)*u**2-rho*(1-h**2) == -(1-a+rho)*u*(h-h0), "A (7) density factorization")
    check(h*(1-g)**2+lam*w*g-(h-g) == g*(1-2*h+h*g+lam*w), "A K")
    check((1-a)*h-a**2*u == k*(h-h0) and k*u0 == 1-a, "A Delta")
    check((1-a)*h*u**2-a**2*u**3 == (1-a)*u*(h-h0)-k*u*(h-h0)**2,
          "A closure identity")


# Sections 4 and 5. Decimal strings have their exact terminating values.
A0, H, S = F(1, 32), F(".00945"), F(".0755")
LO, THETA, HI = F(".1394"), F(".139405"), F(".13941")
EPS = F(1, 10**7)
DELTA0 = 2*A0**2 + EPS
K0, H0, _, _, _ = stars(A0)
LAMBDA0 = div(2*A0**2, 1-A0)
GAMMA = F(".53")
F0 = 1+GAMMA*H
WEDGE = 1-HI-3*H
D_PRICE, P_PRICE = F(".00006"), F(".00045")
CP = F(".466974193")
CX, CB = F(1, 10**10), F(".002")


def residual_bounds():
    a, b, h, q = map(var, "abhq")
    k, h0, u0, _, rho = stars(a)
    kb, hb, _, _, _ = stars(b)
    # The factors have the indicated signs for 0 < a <= b <= A0.
    check(0 < 2*A0 < 1 and 0 < LO < THETA < HI < 1, "A parameter signs")
    check(k-kb == (b-a)*(1-a-b), "A k decreases")
    check(hb-h0 == div((b-a)*(a+b-a*b), k*kb), "A h* increases")
    check(div(2*b**2, 1-b)-div(2*a**2, 1-a) ==
          div(2*(b-a)*(a+b-a*b), (1-a)*(1-b)), "A lambda increases")
    check((K0, H0, LAMBDA0) == (F(993, 1024), F(1, 993), F(1, 496)),
          "A endpoint k, h*, lambda")
    check(2*a**2-(1-a-rho) == div(4*a**4, 1-a+2*a**2), "A degree slack")
    check(a*(1-h)**2-a+2*q*h-h**2 == h*(2*q-2*a-(1-a)*h),
          "A (1) complementary weights")
    gap = 2*LO-2*A0-H
    check(0 < H < 1 and gap > 0 and DELTA0 == F(".001953225"),
          "A residual positivity")
    check(H*gap == F(".0019547325") > DELTA0 and
          H*gap-DELTA0 == F(".0000015075"), "A fractional subset")
    check(S > A0 and (S-A0)**2 == F(".0019580625") > DELTA0,
          "A (2) part-size radical")
    check(WEDGE == F(".83224") > 0, "A (4) wedge denominator")
    check((1-a)*h-a**2*(1-h) == k*(h-h0) and k*u0 == 1-a, "A Delta")
    check(div(((1-a)*(1-h)**2)**2, (1-h)*div((1-a)**2, a**2)) ==
          a**2*(1-h)**3, "A conditional Cauchy-Schwarz main term")


def normal_pairs():
    p, v, b, m, r, a, u, e, d, n, s = map(var, "pvbmrauedns")
    check(m+v-p-b == m-(p-v+b) and 2*(p-v)-(p-v+b) == p-v-b,
          "A greedy m, slack")
    check(s-d+r == s+(r-d), "A missing degree with internal neighbors removed")
    check(n*(s-n)-n*(s-d) == n*(d-n), "A row 3 d_N <= d")
    check(a*u*r+div(e**2, 4)-r*(a*u+e-r) == (r-div(e, 2))**2, "A rows 2,3 square")
    geom = F(".03126")
    check(geom > 0 and 2*geom**2 == F(".0019543752") > DELTA0,
          "A (9) geometric mean")
    internal = HI+A0
    cross = 2*(A0+div(HI+H+A0, 2))
    total = internal+cross+geom
    check(internal == F(".17066") and cross == F(".24261")
          and total == F(".44453"), "A (9) coefficients")
    # w represents sqrt(v_y), B is the exceptional internal mass.
    w, B = map(var, "wB")
    local = (internal*(p-v-B)+2*(p-v)*(A0+div(HI+H+A0+w, 2))
             + geom*(p-v)+div(v, 4))
    check(local == total*(p-v)+(p-v)*w+div(v, 4)-internal*B, "A local normal bound")
    yp, yv = F(".0044"), F(".111")
    check(4*yp*yv == F(".0019536") > DELTA0, "A pointwise Young")
    check(total+yp == F(".44893") and
          F(1, 4)+yv-total == -F(".08353") <= -F(".0835"), "A (Q') p,v")
    check(1-GAMMA*H > 0 and (1-GAMMA*H)**2 == F(".99000808507225") > F(".99")
          and F0**2 == F("1.01004208507225") < F("1.0101"), "A f^2 extrema")


def exceptional_pairs():
    r, d, j, h, b = map(var, "rdjhb")
    c = 1-h-d-j
    check(c*r+d+j == (1-h)*r+(1-r)*(d+j), "A (10) full j-loss")
    split, end = F(".65"), 1-LO
    extra, dc, jc, bc = F(".0133"), F(".0658"), F(".1394"), F(".172")
    target = (1+extra)*r+dc*d+jc*j-bc*b
    saving, cost = 1-H-S-split, extra+2*H+HI
    check(saving == F(".26505") and cost == F(".17161") > 0, "A low r costs")
    low = (1-H-S)*(d+j) + c*r - (H+HI)*r
    residuals = (saving-dc-cost, saving-jc, bc-cost)
    check(residuals == (F(".02764"), F(".12565"), F(".00039"))
          and min(residuals) > 0, "A low r residuals")
    check(low-target == residuals[0]*d+residuals[1]*j+residuals[2]*b
          + cost*(d+b-r)+(split-r)*(d+j)+(H-h)*r,
          "A low r, two H terms and internal allowance")
    reserve = F(".003")
    price = H+A0+reserve
    z = extra+H
    check(0 < split < end == F(".8606") and 1-end == jc > dc > 0
          and price == F(".0437") and z == F(".02275"), "A high r signs")
    high = (1-H)*r-(H+A0)+(1-r)*(d+j)
    check(high-target-reserve == (1-r-dc)*d+bc*b-z*r-price+(1-r-jc)*j,
          "A high r branch reduction")

    def arc(x):
        return x*(1-x-dc-z)

    # The difference from the chord is nonnegative on this closed interval.
    check((end-split)*arc(r)-(end-r)*arc(split)-(r-split)*arc(end)
          == (end-split)*(r-split)*(end-r), "A quadratic concavity")
    check(arc(split) == F(".1699425") > price and
          arc(end) == F(".04376151") > price and
          arc(end)-price == F(".00006151"), "A quadratic endpoints")
    check(bc-z == F(".14925") > 0 and (bc-z)*split == F(".0970125") > price,
          "A linear branch")
    check(H*S == F(".000713475") < 4*reserve*F(".060"), "A (Loss) part-size Young")


def weighted_variance():
    h, g, w, lam, u = map(var, "hgwlu")
    kernel = h*(1-GAMMA*g)**2 + GAMMA*lam*w*g
    twice, square = 2*GAMMA, GAMMA**2
    check((twice, square) == (F("1.06"), F(".2809")), "A weight parameters")
    check(kernel-(h-g) == g*(1-twice*h+square*h*g+GAMMA*lam*w),
          "A signed kernel")
    check(1-H*(twice+square*H) > 0 and twice-square*H > 0 and
          1+GAMMA*LAMBDA0 < F("1.0011"), "A (11) kernel endpoints")
    check(-(twice-square*H)*(1-H)**2 + H*(twice+square*H)*(1+H) < -1,
          "A (12) variance cancellation")
    check(-(1-H)**2+2*H < 0, "A signed correction")
    check(F("1.0011")**2*S < 4*F(".98")*F(".021")*K0*(1-H),
          "A variance Young")
    check(1-F(".98") == F(".02") > 0, "A remaining stability")
    check(u*g == (u+g)*g-g**2 and u**2*g == (u+g)*u*g-u*g**2,
          "A mean and quadratic splitting with g=Delta, u+g=u*")


def stability_closure():
    # U=(1-a)E[u Delta], V=k E[u Delta^2], l=lambda F0.
    U, V, l, A, D, L, p, v, B = map(var, "UVlADLpvB")
    normal = F("1.0101")*(F(".44893")*p-F(".0835")*v-F(".17066")*B)
    loss = (F("1.0133")*A+F(".0658")*D+F(".1394")*L
            -F(".172")*B-H*p-F(".060")*v)
    combined = (U-V + F(".98")*V+F(".021")*v + l*(2*p+A)
                + normal-F(".99")*loss)
    # Independently expanded, so both the signs and the rounding are tested.
    c1 = (U-F(".02")*V + (l-F("1.003167"))*A - F(".065142")*D
          - F(".138006")*L + (F("1.0101")*F(".44893")+F(".99")*H+2*l)*p
          - F(".00394335")*v-F(".002103666")*B)
    check(combined == c1, "A (C1) polynomial coefficients")
    lmax = LAMBDA0*F0
    check(1+H0+lmax < F("1.00304") < F("1.003167") == F(".99")*F("1.0133"),
          "A alpha coefficient before and after (7)")
    check(2*lmax < F(".00406") and 3*(1+H0) < F("3.00303"), "A p,L rounding")
    check(F("1.0101")*F(".44893")+H+F(".00406") == CP, "A p envelope")
    cl = F("3.00303")-F(".99")*F(".1394")
    check(cl == F("2.865024") > 0, "A L envelope")
    hs, rho, star, mean, J = map(var, "hrsmJ")
    error = div(1+hs, 2)*((rho-mean)-(rho-star)*(1-J))
    check(error == div(1+hs, 2)*(star-mean+(rho-star)*J), "A (7) restored RHS")
    after_mean = c1-U+(1+hs)*(A-div(p, 2)+3*L)+error
    # Account for every discarded term as a nonnegative difference.
    rounded = error-F(".02")*V-F(".065142")*D+(CP-F(1, 2))*p+cl*L
    slack = ((F("1.003167")-1-hs-l)*A + (F("3.00303")-3*(1+hs))*L
             + (F(".00406")-2*l+F(".01")*H+div(hs, 2))*p
             + F(".00394335")*v+F(".002103666")*B)
    check(rounded-after_mean == slack, "A (7) to (13) coefficient slack")
    rd = WEDGE*(F(".065142")-D_PRICE)-2*H*cl
    rp = WEDGE*(F(1, 2)-CP-P_PRICE)-H*cl
    check(rd == F(".00001489008") > 0, "A (13) R_D exact")
    check(rp == F(".00003641281768") > 0, "A (13) R_p exact")
    final = error-D_PRICE*D-P_PRICE*p-F(".02")*V
    check(WEDGE*(final-rounded) == rd*D+rp*p+cl*(H*(2*D+p)-WEDGE*L),
          "A (4) and (13) final polynomial identity")


def theorem_a():
    density_identities()
    residual_bounds()
    normal_pairs()
    exceptional_pairs()
    weighted_variance()
    stability_closure()
    check(CP < (1-A0)*(1-H0), "A signed mean before (7)")
    check((1-GAMMA*H)**2-F(".99") == F(".00000808507225"), "A weight margin")
    print("A  PASS  t >= 32, (Q'), (Loss), variance, signed mean, (C1), (13)"
          "  R_D=.00001489008  R_p=.00003641281768")


def pruning_envelopes():
    # The bounds are uniform in 0 < a <= A0. All powers of a
    # left after division by a^2 or a^3 have nonnegative coefficients.
    check(div(2, EPS) == 2*10**7 and 2*10**7*CX == CB, "B pruning coefficient")
    m, d, r, s = map(var, "mdrs")
    check(r*(m**3-(m-1)**3)-3*d*m**2 == 3*(r-d)*m**2-(3*m-1)*r,
          "B (15) potential difference")
    M = 3*10**7+s
    positive(10**7*(EPS*M**2-3*M+1), [10**7, 3*10**7, 1],
             "B potential decrease for m >= 30000000")
    beta = CB*A0**3
    check(beta == F(1, 16384000) < THETA-LO == HI-THETA == F(".000005")
          and beta < F(1, 2), "B stopping and label perturbation")
    check(H+beta < F(".01"), "B restored cutoff")
    check(2*(1-beta)**3 > 1, "B (16) restricted deficit")
    check(div(1+H0, D_PRICE) < 17000, "B (17) D'")
    check(div(1+H0, P_PRICE) < 2500, "B (17) p', b'")
    check(div(H*(2*17000+2500), WEDGE) < 415, "B (17) L'")
    check(max(17000, 2*2500, 2500, 415)*CX+3*CB == F(".0060017") < F(".007"),
          "B (19) restored D, enlarged P, b, L")
    check(2500*CX+2*CB == F(".00400025") and 1-(2500*CX+2*CB)*A0 > F(".99"),
          "B (20) restored mu")


def configuration_bounds(charges):
    mu = F(".99")
    cutoff = F(".01")
    check(H+2*CB*A0**3 == F(".0094501220703125") < cutoff, "B uniform G_x")
    # The cutoff costs beta before the two unconditional survival losses.
    ratio = div(CB*A0, mu)
    keep = (1-cutoff)*(1-THETA)-2*cutoff
    check(ratio == F(1, 15840) and keep > 0, "B beta_0/mu_A and union bound")
    inner = keep*(F(1, 2)-ratio)-2*ratio
    check(inner == F(".4158157378125") > F(".41"), "B inside the square")
    lower = F(".41")**2*mu
    check(lower == F(".166419"), "B (22) lower bound")
    den = 1-THETA-3*F(".01")
    check(den == F(".830595") > F(".83") > 0, "B initial wedge")
    initial, wedges, table = charges
    check(initial == Counter(D=2, b=1) and wedges == Counter(L=2)
          and table == Counter(b=3, D=2, P=2), "B (23) charge counts")
    upper = (div(sum(initial.values()), F(".83"))+sum((wedges+table).values()))*F(".007")
    check(upper == (div(3, F(".83"))+9)*F(".007") == F(7329, 83000)
          < F(".089") < lower,
          "B (23) contradiction")


def sharpness():
    check(prime(31) and stars(A0)[-1] == F(961, 994), "A/B prime-power endpoint")
    x = var("x")
    independent = rat(1)
    for i in range(1, 5):
        independent *= 1-x**i
    check(independent == 1-x-x**2+2*x**5-x**8-x**9+x**10, "B independent 4-tuples")
    check(stars(div(x, 1+x))[-1] == div(1, 1+x+2*x**2), "B t=q+1, x=1/q")
    check((1+x+2*x**2)*(1-x-x**2+3*x**3)-1 == x**4+6*x**5, "B rho*")
    check((1-x)*(1-x**2)*(1-div(x**3, 1-x)) == 1-x-x**2+x**5, "B uniform tail")
    check(div(F(1, 2)**3, 1-F(1, 2)) < 1, "B tail positive")
    y = var("y")
    check((1-x)*(1-y)-(1-x-y) == x*y, "B product induction")


# A literal is (kind, coordinates). A/N and I/M are complementary unordered
# indicators. For C/c (same part / its negation), only the endpoints commute.
def lit(kind, labels):
    check(kind in ("A", "N", "I", "M", "C", "c"), "B indicator kind")
    arity = 3 if kind in ("A", "N") else 4
    check(len(set(labels)) == len(labels) == arity, "B distinct formal slots")
    keep = 2 if kind in ("C", "c") else 0
    return kind, labels[:keep]+"".join(sorted(labels[keep:]))


def negate(atom):
    kind, labels = atom
    return lit({"A": "N", "N": "A", "I": "M", "M": "I", "C": "c", "c": "C"}[kind],
               labels)


def normals(centers_and_pair):
    ij, kl = centers_and_pair[:2], centers_and_pair[2:]
    return {lit("N", ij+k) for k in kl}


def error(kind, slots):
    """Evaluate the factors in (18), including 1-C on missing memberships."""
    i, j, k, l = slots
    if kind == "b":
        return {lit("I", slots), lit("C", slots)}
    check(kind in ("D", "P"), "B error type")
    base = lit("A", i+k+l) if kind == "D" else lit("M", slots)
    return normals(slots) | {base, lit("c", slots)}


def integration(charge, order, universe):
    """Certify that the first integration cancels W using (21)."""
    support = set().union(*(set(labels) for _, labels in charge))
    check(len(support) == 4 and support <= set(universe), "B four-variable charge")
    check(set(universe)-support == set(order) and len(order) == len(set(order)),
          "B exact unused coordinates")
    first = order[0]
    # (retained exceptional indicator, denominator after comparison).
    # For y the order comparison h_xz <= h_xy comes from B_xyz.
    recipes = {"y": ("xyz", "xz"), "z": ("xyz", "xy"), "w": ("xyw", "xy")}
    check(first in recipes and first not in support, "B (21) first integration")
    triple, pair = recipes[first]
    check(triple in ("xyz", "xyw") and set(triple)-{first} == set(pair)
          and first in triple, "B (21) defining mean")
    if first == "y":
        check((triple, pair) == ("xyz", "xz"), "B ordered denominator")
    else:
        check(pair == "xy", "B unchanged denominator")


def partition_states(centers, vertices):
    """All partitions of every subset. -1 means no part, even for two absences."""
    states = []
    for labels in product((-1, 0, 1, 2), repeat=3):
        present = [i for i in labels if i >= 0]
        # Restricted growth strings remove color permutations.
        if any(i > 1+max(present[:j], default=-1) for j, i in enumerate(present)):
            continue
        facts = set()
        for i, j in combinations(range(3), 2):
            kind = "C" if labels[i] >= 0 and labels[i] == labels[j] else "c"
            facts.add(lit(kind, centers+vertices[i]+vertices[j]))
        left, mid, right = vertices
        check(not {lit("C", centers+left+mid), lit("C", centers+mid+right)} <= facts
              or lit("C", centers+left+right) in facts, "B transitivity "+centers)
        states.append((len(present), facts))
    check(Counter(n for n, _ in states) == {3: 5, 2: 6, 1: 3, 0: 1},
          "B five partitions and ten partial states")
    return [facts for _, facts in states]


def deletion_support():
    # Test the support in (22) under all four survival patterns.
    # One normal endpoint of B-mass 1/1024 has a part iff both tests pass.
    for tv, tz in product((0, 1), repeat=2):
        normal = 1
        mass = F(1, 1024)
        parts = [mass if tv and tz and normal else F(0)] + [F(0)]*31
        lhs = sum(m**2 for m in parts)
        unrestricted = A0*(mass*normal)**2
        supported = A0*(mass*normal*tv*tz)**2
        check(lhs >= supported and sum(parts) == mass*normal*tv*tz,
              "B conditional support with both survival indicators")
        if not tv or not tz:
            check(lhs == supported == 0 < unrestricted, "B both survival tests are necessary")
            check(lit("c", "uvzw") in error("P", "uvzw") and
                  lit("N", "uvz") in error("P", "uvzw"), "B enlarged P support")


def initial_wedge():
    # Test vertex s, after integrating away u and v.
    test = {lit("A", "xyz"), lit("A", "xyw"), lit("N", "xzw"),
            lit("I", "xszw"), *(lit("N", "xs"+k) for k in "yzw")}
    rows = (("D", "xsyz", "w"), ("D", "xsyw", "z"), ("b", "xszw", "y"))
    charges = []
    for kind, slots, order in rows:
        charge = error(kind, slots)
        integration(charge, order, "xyzws")
        check({f for f in charge if f[0] not in ("C", "c")} <= test,
              "B initial test premises")
        charges.append(charge)
    for state in partition_states("xs", "zyw"):
        check(any(charge <= test | state for charge in charges), "B initial wedge cover")
    return Counter(kind for kind, _, _ in rows)


def open_wedges(known):
    # Requested normality, prior exceptional and normal facts, then the
    # four slots (outer link, apex, two leaves) and integration order.
    rows = (("uxz", "xyz", "uxy", "xzuy", "wv"),
            ("uzw", "xzw", "uxz", "zwux", "yv"))
    charges = []
    for need, exceptional, normal, (i, j, k, l), order in rows:
        charge = {lit("A", need), lit("A", exceptional), lit("N", normal)}
        check(charge == {lit("A", i+j+k), lit("A", i+j+l), lit("N", i+k+l)},
              "B relabeling of open wedge L")
        conclusion = lit("N", need)
        check(charge-{negate(conclusion)} <= known, "B earlier wedge premises")
        integration(charge, order, "xyzuvw")
        charges.append(charge)
        known.add(conclusion)
    return charges


def implication_rows(known, zu, xu):
    """Compare each independent premise/conclusion with its proposed charge."""
    rows = (
        (("Cuvzw",), "Muvzw", "b", "uvzw", "yx"),
        (("Axzw",), "Czuxw", "D", "zuxw", "yv"),
        (("Muvzw",), "Czuvw", "P", "zuvw", "yx"),
        (("Czuxw", "Czuvw"), "Czuxv", None, "", ""),
        (("Czuxv",), "Muzxv", "b", "zuxv", "wy"),
        (("Muzxv",), "Cxuzv", "P", "xuzv", "wy"),
        (("Axyz",), "Cxuyz", "D", "xuyz", "wv"),
        (("Cxuyz", "Cxuzv"), "Cxuyv", None, "", ""),
        (("Cxuyv",), "Muxyv", "b", "xuyv", "zw"),
    )
    charges = []
    counts = Counter()
    for index, (raw, result, kind, slots, order) in enumerate(rows, 1):
        premises = {lit(s[0], s[1:]) for s in raw}
        conclusion = lit(result[0], result[1:])
        check(premises <= known, f"B row {index} available premises")
        if kind is None:
            check(index in (4, 8), "B only transitivity is free")
            states = zu if index == 4 else xu
            check(any(premises <= state for state in states), "B nonvacuous premises")
            check(all(not premises <= state or conclusion in state for state in states),
                  f"B row {index} transitivity including absent memberships")
        else:
            check(normals(slots) <= known, f"B row {index} both normalities")
            charge = error(kind, slots)
            needed = set() if kind == "b" else normals(slots)
            check(charge == premises | {negate(conclusion)} | needed,
                  f"B row {index} exact failure indicator")
            integration(charge, order, "xyzuvw")
            charges.append(charge)
            counts[kind] += 1
        if conclusion[0] == "C":
            check(normals(conclusion[1]) <= known, "B same-part support")
        known.add(conclusion)
    check(conclusion == negate(lit("I", "xyuv")), "B final edge contradiction")
    return charges, counts


def implication_certificate():
    check(lit("A", "xyz") == lit("A", "yzx") and lit("M", "xyuv") == lit("M", "xuyv")
          and lit("C", "uvzw") == lit("C", "uvwz") != lit("C", "vuzw"),
          "B indicator symmetries")
    # Reversing either ordered center selects the wrong triple.
    check(lit("A", "xzw") not in error("D", "uzxw") and
          lit("A", "xyz") not in error("D", "uxyz"), "B center-order regression")
    deletion_support()
    initial = initial_wedge()
    start = {lit("A", "xyz"), lit("A", "xyw"), lit("I", "xyuv"),
             lit("N", "uxy"), lit("N", "uxv"), lit("C", "uvzw")} | normals("uvzw")
    known = start | {lit("A", "xzw")}
    wedges = open_wedges(known)
    check({labels for typ, labels in known if typ == "N"} ==
          {lit("N", s)[1] for s in ("uxy", "uxv", "uxz", "uzw", "uvz", "uvw")},
          "B all six available normalities")
    zu = partition_states("zu", "xwv")
    xu = partition_states("xu", "yzv")
    table, counts = implication_rows(known, zu, xu)

    # Pointwise union under the starting support. Include every assignment
    # of the free triples and four-edges, even if incompatible with a part.
    errors = [{lit("N", "xzw")}] + wedges + table
    free = [lit("A", s) for s in ("xzw", "uxz", "uzw")]
    free += [lit("I", s) for s in ("uvzw", "zuxv")]
    cases = 0
    for bits in product((0, 1), repeat=len(free)):
        facts = start | {f if bit else negate(f) for f, bit in zip(free, bits)}
        for left, right in product(zu, xu):
            point = facts | left | right
            check(sum(charge <= point for charge in errors) >= 1, "B pointwise union")
            cases += 1
    check(cases == 7200, "B pointwise case count")
    raw_cover()
    return initial, Counter(L=len(wedges)), counts


def raw_cover():
    """Check all 2^5 * 4^6 = 131,072 assignments using named colors."""
    def same(i, j):
        return i >= 0 and i == j

    states = list(product(range(-1, 3), repeat=3))
    count = 0
    sole = Counter()
    # Three exceptional triples, two four-edges and six color/absence slots.
    for xzw, uxz, uzw, uvzw, uzxv in product((False, True), repeat=5):
        for (x, w, v), (y, z, vp) in product(states, repeat=2):
            fired = (
                not xzw, uxz, uzw and xzw and not uxz,
                uvzw,
                xzw and not uxz and not uzw and not same(x, w),
                not uvzw and not uzw and not same(v, w),
                uzxv and same(x, v),
                not uzxv and not uxz and not same(z, vp),
                not uxz and not same(y, z),
                same(y, vp),
            )
            check(any(fired), "B raw cover")
            if sum(fired) == 1:
                sole[fired.index(True)] += 1
            count += 1
    check(count == 2**5 * 4**6 == 131072, "B raw cover count")
    check([sole[i] for i in range(10)] == [549, 7124, 468, 81, 81, 81, 27, 27, 27, 9],
          "B each charge fires alone with the expected multiplicity")


def theorem_b():
    pruning_envelopes()
    configuration_bounds(implication_certificate())
    sharpness()
    print("B  PASS  t >= 32, r >= 4, pruning, survival, 7,200 cases, 131,072 raw assignments,"
          " E[X]/mu_A >= .4158157378125, .166419 > .089 > 7329/83000, prime-power tail")


if __name__ == "__main__":
    arithmetic_audit()
    theorem_a()
    theorem_b()
    theorem_c()
    for order in (2, 3, 5, 7):
        plane(order)
    theorem_d()
    print("PASS  All exact checks completed.")
