"""Exact mask, polynomial and finite probability checks for the bipartite apex."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

if not __debug__:
    raise SystemExit("Run without -O so that all checks execute.")

H = Q(1, 2)


class Poly:
    """Sparse Q-polynomials. A sorted string is a monomial, e.g. 'ffw'."""
    def __init__(self, a):
        if isinstance(a, dict):
            self.d = {k: v for k, v in a.items() if v}
        elif isinstance(a, Poly):
            self.d = a.d
        elif isinstance(a, str):
            self.d = {a: Q(1)}
        else:
            assert isinstance(a, (int, Q))
            self.d = {"": Q(a)} if a else {}

    def __add__(self, other):
        d = self.d.copy()
        for k, v in Poly(other).d.items():
            d[k] = d.get(k, 0) + v
        return Poly(d)

    __radd__ = __add__

    def __mul__(self, other):
        d = {}
        for k, v in self.d.items():
            for j, u in Poly(other).d.items():
                key = "".join(sorted(k+j))
                d[key] = d.get(key, 0) + v*u
        return Poly(d)

    __rmul__ = __mul__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __truediv__(self, n):
        return self * (Q(1)/n)

    def __pow__(self, n):
        assert n >= 0
        return prod([self]*n, start=Poly(1))

    def __eq__(self, other):
        return self.d == Poly(other).d

    def at(self, **values):
        return sum((v*prod(values.get(c, Poly(c)) for c in k)
                    for k, v in self.d.items()), Poly(0))


bits = (0, 1)
F, strip = 0b0111, 0b1010


def edge(mask, x, y):
    return (mask >> (2*x+y)) & 1


def compatible(a, b):
    return not any(edge(a, x, y)*edge(a, z, w)*edge(b, x, z)*edge(b, y, w)
                   for x, y, z, w in product(bits, repeat=4))


def density(mask, y):
    weights = (1-y, y)
    return sum(weights[i]*weights[j]*edge(mask, i, j) for i, j in product(bits, repeat=2))


def section(mask, color, flip, q=H):
    return sum((q if i else 1-q)*edge(mask, *((i, color) if flip else (color, i)))
               for i in bits)


def apex():
    q, p, s = map(Poly, "qps")
    N, D = 1-q*q, 2-q*q-q/2
    assert compatible(F, strip) and density(F, q) == N
    d0, d1 = [p*section(F, i, 0, q)+(1-p)*(section(strip, i, 0, q)
                                            +section(strip, i, 1, q))/2 for i in bits]
    assert d0 == p+(1-p)*q/2 and d1 == p*(1-q)+(1-p)*(1+q)/2
    assert (1-p)*N-d0 == D*(1-p)-1
    assert d1-d0 == (1-p)/2-p*q
    assert (1-q/2)*((1-p)*N)+N*d0 == N
    assert N == D-1+q/2 and H-q*(D-1) == (1-q)**2/2+q**3
    point = dict(q=Q(1, 4), p=Q(13, 29))
    assert ((1-p)*N).at(**point) == d0.at(**point) == Q(15, 29) > H
    assert d1.at(**point) == Q(79, 116)
    assert (p*q).at(**point) == Q(13, 116)
    assert D-H == (1-q)*(q+Q(3, 2))
    # M*D-N = (1-M)(q-q*)^2 in Q[s]/(s^2-3), where s is positive.
    opt, value = 2-s, (24-4*s)/33
    assert Q(5, 3)**2 < 3 < Q(7, 4)**2
    assert opt.at(s=Q(5, 3)) == Q(1, 3) and opt.at(s=Q(7, 4)) == Q(1, 4)
    assert 1-value == (9+4*s)/33
    assert D-1 == Q(13, 18)+(Q(1, 3)-q)*(Q(5, 6)+q)
    gap = value*D-N-(1-value)*(q-opt)**2
    reduced = {}
    for key, v in gap.d.items():
        k = key.count("s")
        rem = key.replace("s", "")+"s"*(k % 2)
        reduced[rem] = reduced.get(rem, 0)+v*3**(k//2)
    assert not Poly(reduced).d
    # Explicit finite existence by the one-sided Hoeffding bound.
    size = Poly("n")
    for i, d in enumerate((d0, d1)):
        finite = (size*p-1)*(1-i*q)+(size*(1-p)-1)*(q+i)/2
        correction = 1-i*q+(q+i)/2
        assert size*d-finite == correction
        assert all(0 <= correction.at(q=j).d[''] < 2 for j in bits)
    k = 29*500001
    n = 404*k
    other = dict(q=Q(4, 15), p=Q(179, 404))
    rate = Q(209, 404)
    assert (225*k) % 2 == 1 and ((1-p)*N).at(**other) == d0.at(**other) == rate
    assert (d1-d0).at(**other).d[""] > 0
    assert rate-Q(15, 29) == Q(1, 11716)
    loss = Q(n, 11716)-2
    assert n == 5858011716 and n % 29 == 0
    assert loss > 0 and 2*loss**2/n > 85 and n*n < 2**85
    print("Apex rates 15/29, 79/116, 13/116 and optimum (24-4 sqrt(3))/33 verified")
    print("Finite existence at n =", n, "by the one-sided deviation bound")


apex()


def positive(p, lo=0, hi=1, strict=True, pieces=1):
    """Check all Bernstein coefficients on each closed rational subinterval."""
    lo, hi = Q(lo), Q(hi)
    names = set("".join(p.d))
    assert len(names) <= 1 and lo < hi and pieces > 0
    var = next(iter(names), "x")
    n = max(map(len, p.d), default=0)
    step = (hi-lo)/pieces
    bounds = []
    for j in range(pieces):
        a = p.at(**{var: lo + j*step + step*Poly("x")}).d
        for i in range(n+1):
            b = sum(a.get("x"*k, 0)*Q(comb(i, k), comb(n, k)) for k in range(i+1))
            assert b > 0 or (not strict and b == 0), (p.d, j, i, b)
            bounds.append(b)
    return min(bounds)


def binary_internal():
    # No non-constant 2-color words beyond these cases (up to reversal
    # and complementation). Tetrahedron edges are 12,13,14,23,24,34.
    canon={2:set(),3:set(),4:set()}
    def word(a,b,c): return 4*a+2*b+c
    forbidden=[{word(a,b,d),word(a,c,e),word(b,c,f),word(d,e,f)}
               for a,b,c,d,e,f in product(range(2),repeat=6)]
    valid=set()
    for mask in range(256):
        P={i for i in range(8) if mask>>i&1}
        if any(k<=P for k in forbidden): continue
        valid.add(mask)
        assert not (P & {0,7}) and len(P)<=4
        if len(P)<2: continue
        def rev(t): return ((t&1)<<2)|(t&2)|(t>>2)
        canon[len(P)].add(min(tuple(sorted(f(t)^bit for t in P))
                              for f in (rev,lambda x:x) for bit in (0,7)))
    assert {m for m in valid if not any(m!=r and (m&r)==m for r in valid)}=={14,42,60,84,102,112}
    assert canon[3]=={(1,2,3),(1,2,5),(1,2,6)} and canon[4]=={(1,2,5,6)}
    assert all(z in {(1,2),(1,4)} or sum(v in (1,2,4) for v in z)==1 for z in canon[2])
    f=Poly("f")
    assert Q(3,4)+Q(4,27)<1
    positive(1-Q(3,4)-f*(1-f), H,1,strict=False)
    positive(1-(H+f/4)-2*f*f*(1-f),H,1,pieces=16)
    positive(1-Q(3,8)*(1+f)-f*(1-f)*(1+f),H,1,pieces=16)
    a,b,u=map(Poly,"abu")
    r,l=(1+a)/2,(1+b)/2
    assert 4*((r-l)**2-4*(1-r-l))==(a-b)**2+8*(a+b)
    assert H-(r+l)/2-u*(r-l)+2*u*u == (4*u-(r-l))**2/8+(4*(1-r-l)-(r-l)**2)/8
    positive(4-25*a/4,0,H)
    assert ((a-b)**2+8*(a+b)).at(b=-3*a/2)==a*(25*a/4-4)
    print('PASS binary K4 cases and deficit inequalities')


binary_internal()
