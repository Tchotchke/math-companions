"""Finite checks for balanced tensors, strictness and the effective odd bound."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb

import boxes
import odd


def balanced_identity():
    """Collect all 64 signed terms symbolically, before inserting tensor laws."""
    vertices = range(4)
    edges = tuple(combinations(vertices, 2))
    triangles = [set(combinations(t, 2)) for t in combinations(vertices, 3)]
    forests, cycles, bare, pendants = Counter(), [], Counter(), Counter()
    for size in range(7):
        for graph in combinations(edges, size):
            degrees = sorted(sum(i in e for e in graph) for i in vertices)
            found = [i for i, tri in enumerate(triangles) if tri.issubset(graph)]
            if size >= 5:
                continue
            if found:
                (tri,) = found
                if size == 3:
                    bare[tri] += 1
                else:
                    assert degrees == [1, 2, 2, 3]
                    pendants[tri] += 1
            elif size == 4:
                assert degrees == [2, 2, 2, 2]
                cycles.append(graph)
            else:
                forests[size] += (-1)**size
    assert all(bare[i] == 1 and pendants[i] == 3 for i in vertices)
    assert [forests[d] for d in vertices] == [1, -6, 15, -16]
    assert len(cycles) == 3 and forests[3] + len(cycles) == -13
    assert comb(6, 5) - 1 == 5 and 1 - 3*F(1, 3) == 0
    # For each actual failure graph, the last difference is >= 5*1_{K4}.
    for size in range(7):
        assert comb(size, 5) - comb(size, 6) >= 5*comb(size, 6)
    # Polynomial identity for the construction, including t=0.
    for r in range(3, 9):
        assert odd.evaluate(odd.numerator(r-3), 1) == r**4-6*r**3+15*r*r-13*r-3
    assert F(odd.evaluate(odd.numerator(0), 1), 3**4) == F(4, 27)


def cycle_type(p):
    unused, lengths = set(range(len(p))), []
    while unused:
        i = next(iter(unused))
        n = 0
        while i in unused:
            unused.remove(i)
            n += 1
            i = p[i]
        lengths.append(n)
    return tuple(sorted(lengths))


def balanced_permutations(r):
    """The three root edges are identities. Enumerate all other edge maps."""
    states = tuple(range(r))
    perms = list(permutations(states))
    reps = perms if r == 3 else list({cycle_type(p): p for p in perms}.values())
    assert len(reps) == {3: 6, 5: 7}[r]
    h_num = r**4 - 6*r**3 + 15*r**2 - 13*r

    def distance(p, b):
        return sum(i != j for i, j in zip(p, b))

    # For states a,b,c at vertices 2,3,4, store the count of possible
    # root states giving exactly j failures on edges 12,13,14.
    root = []
    for a, b, c in product(states, repeat=3):
        count = Counter((i == a) + (i == b) + (i == c) for i in states)
        root.append((a, b, c, count[0], count[2], count[3]))

    checked, best = 0, 0
    for p in reps:
        inv = tuple(p.index(i) for i in states)
        for u, v in product(perms, repeat=2):
            # Count closures directly in orders 1234, 1243, 1324.
            closed = (sum(v[p[i]] == i for i in states),
                      sum(u[i] == v[i] for i in states),
                      sum(u[inv[i]] == i for i in states))
            steps = (distance(inv, v), distance(u, v), distance(p, u))
            assert tuple(r-c for c in closed) == steps
            loss = sum(steps)
            assert loss >= distance(p, inv)
            triangle = sum((p[i] == i) + (u[i] == i) + (v[i] == i)
                           + (v[p[i]] == u[i]) for i in states)
            success = five = full = 0
            for a, b, c, n0, n2, n3 in root:
                other = (p[a] == b) + (u[a] == c) + (v[b] == c)
                if not other:
                    success += n0
                elif other == 2:
                    five += n3
                elif other == 3:
                    five += n2
                    full += n3
            # In units of q^4 each five-failure word contributes one
            # and each six-failure word contributes six minus one.
            assert h_num - success == loss + (r-3)*triangle + five + 5*full
            if p != inv:
                assert distance(p, inv) >= 3
            elif loss:
                assert loss >= 4
            else:
                assert p == u == v == inv
                assert full == sum(p[i] == i for i in states) >= 1
            assert h_num - success >= 3
            best = max(best, success)
            checked += 1
    assert best == h_num - 3
    assert checked == {3: 216, 5: 100800}[r]
    print(f"r={r}: {checked} permutation triples, balanced deficit exactly 3 in units of q^4")


def strictness():
    q = F(1, 23)
    H = 1-6*q+15*q*q-13*q**3
    assert 1-3*q > 0 and H-(1-3*q)**2 == q*q*(6-13*q) > 0
    assert 57 > 52*q and 60 > 52*q  # degree and minimum endpoints
    slack = (1-(1-F(25, 3)*q)**3)/q - (19-57*q+52*q*q)
    assert slack == 6-F(454, 3)*q+F(14221, 27)*q*q == F(5941, 14283) > 0
    assert 2*F(14221, 27)*q < F(454, 3)
    margins = []
    for (P, Q, _), eta in zip(boxes.cases, (F(7, 4), F(11, 5))):
        assert 13*q < 5+eta
        margins.append(1-(5+eta)*q+F(13, 2)*q*q-F(P+Q, boxes.K))
    assert margins == [F(847, 66125), F(3503, 264500)] and min(margins) > 0
    # At fixed order: clear denominators with u^2=2A/q^3, ell=q*u^2.
    # Polynomial identities in q,u after substituting A=q^3*u^2/2.
    for q, u in product(map(F, range(1, 6)), map(F, range(4))):
        r, A = 1/q, q**3*u*u/2
        ell = 2*A/q**2
        assert r*2*A/q**2 == u**2
        assert ((q+2*A)/q**2 + 2*24*u + u*u - r*(1-2*ell)
                == 2*A/q**2 + 48*u + u*u + 2*r*ell)
        assert ((q+2*A)/q + 24*q*u - (1-ell) == 2*A/q + 24*q*u + ell)
        assert q+2*A-2*q*(1-u)+r*q*q == 2*A+2*q*u
        assert q+2*A-(q-q*(u+ell)-u*ell) == 2*A+q*(u+ell)+u*ell
    assert 2*3*2 == 12 and comb(4, 2) == 6
    print("r=23: coefficient margins 847/66125, 3503/264500 and AM-GM slack 5941/14283")


def effective_bound():
    """Exact endpoint certificates for odd r >= 10^8 (q <= 10^-8).

    All upper error estimates are nondecreasing in q after positive
    powers of q are divided out, so the endpoint q = 10^-8 suffices.
    """
    q = F(1, 10**8)
    root = F(1, 10**4)
    assert root * root == q
    k, h, n = 4, 3, comb(4, 2)
    M = k*n
    terms = n*n*h*(6+96*M), 2*n**3*M, 8*n**4*M
    K = max(terms)
    assert M == 24 and terms == (249480, 10368, 248832) and K == 249480
    assert n*(M+2)*q <= K*q < F(1, 2)
    assert 3/(1-K*q) < 6
    assert 2*(h-2) == 2 and 2*6 == 12 and (12*h-16)*M == 480
    # A new arc has two fixed endpoints. Union bounds leave positive mass.
    assert 1-2*M*q == 1-48*q > 1-3*M*q == 1-72*q > 0
    assert (1-48*q)*(1-72*q) > 0

    # Lists and first-order cancellation in the clock expansion (V <= 2880 q^5).
    assert 12 < 4**2
    assert 12*q*root + 2*M*4 + (16+24)*root < 220
    assert h*12 == 36 and comb(h, 2)*220 == 660
    assert 1 - 36*q*q - 660*root > F(1, 2)
    assert 12 + 24*12 + F(480*6, 2) == 1740
    assert 12 + 1740*q < 13
    assert h*(h-1)*2*13 == 156 < 160
    assert 12*q + 2*160 < 330 < 19**2
    assert 12*q + 2*160 + 330 < 660
    assert h*h*660 == 5940 < 6000

    # Cloning, heavy vertices and both transversals at common scale q/50.
    clone = 2**n*n*2*(2*M+1)*(M+1)
    assert clone == 940800
    assert 48*q**3 + F(4, 50) + clone*q < F('0.09')
    assert 160*q < F(1, 50)
    assert 76*root + 640*q + 2*6000*50*q < F('0.09')
    assert 6000*50**2*q <= F('0.15') < 1
    assert 4 - 76*root - F(4, 50) > F('3.91')
    assert F('4.09') - F('3.91') == F('0.18')
    assert 1 - 19*root - 2*F('0.18') > F(1, 2)
    assert 4*6000*q < 1

    # Direct quartic, matched-entry diagonal bound and intermediate errors.
    c = F('0.99')
    assert 5 + F(5, 2)*480 == 1205 and 6 + 26*480 == 12486
    assert 1 - 1205*q - 16*12486*q*q > c and 1 - 72*q > c
    assert 12*(1+4*q)**3 < 13
    # Maximum of b*sqrt(6qX) - cX is (6 b^2 / (4c)) q.
    assert 6*13**2/(4*c) < 257
    assert (3+257*q)/3 < F('1.001')
    assert 1 - F('1.001')/2 - 6*root > F('0.49')
    assert 5*F('0.49')**2 > 1 and c - 30*q > 0
    assert 6*19**2/(4*c) < 548 and 6*19/c < 116
    eta = F('0.000002')
    assert 116*q + 5*q*6 < eta
    small, tau = F(1, 10**5), F(1, 50)
    assert min(F(3, 16), small*(1-small)) > 548*q
    assert tau**3 > 548*q

    # Boundary: control L3 and u_P, then exclude the two exceptional rows.
    excess = F('0.00001')
    assert 548*q < excess
    spread = tau**2 + excess
    assert spread == F('0.00041')
    leak = F('0.002')
    assert 3*spread/(1-tau) < leak < (1-tau)/2
    assert 1 - F('1.001')/2 > F('0.499')
    assert 1 - (1-tau)/2 + leak <= F('0.512')
    assert 1 - F('0.512') - leak >= F('0.486') > eta
    assert F('1.001')/2 < F('0.512')
    tol = F('0.03')
    assert 2*spread == F('0.00082') < tol**2
    assert 2*excess + tau**2 == F('0.00042')
    outside = 1 + 2*excess + tau**2 - 2*(1-F('0.512'))
    assert outside == F('0.02442') and outside/(1-leak) < F('0.025')
    assert F('0.975')*(1-leak) > F('0.973') > F('0.512')+tol
    qp = 2*F('0.025') + leak
    pq = qp + 2*tol
    assert qp == F('0.052') and pq == F('0.112')
    assert pq+leak == F('0.114') and pq+2*leak == F('0.116')
    assert 2-pq-2*(pq+2*leak) == F('1.656') > F('1.041') > 1+2*tau+257*q

    # Integer loss, rebalancing and the final variation in Section 10.
    perturb = 12*4*small
    assert perturb == F(48, 10**5)
    assert 1-small > eta
    assert 3 - 6*eta - perturb > 2 and 3 + 257*q + perturb < 4
    assert 2*small + 116*q < 3*small
    assert 9-F(9, 10) > 0 and 12-F(15, 10) > 0
    assert 1-5*q > 0 and 3*(1-5*q)**2 >= 1
    assert 1-3*q**3 >= F(1, 2) and 6*q <= 3 and 3*q <= 4
    assert 1+4*q <= 2 and 2*q < F(1, 3) and 3*F('0.9')**3 > 2
    assert (15+16+3)*6 == 204 and 204*10 == 2040 and 204*32 == 6528
    assert 2 - 6528*3*small == F('1.80416') > 0
    assert F(1, 2) - 2040*q > 0
    print("q <= 10^-8: list, clone, quartic, diagonal, two-row and variation bounds OK")


def verify():
    balanced_identity()
    balanced_permutations(3)
    balanced_permutations(5)
    strictness()
    effective_bound()
