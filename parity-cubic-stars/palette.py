"""Solver-free certificates for the spine-star projection tests. Python 3.9+."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def edge_csp(T, m, k=4):
    """Direct original face-coloring CSP. No projections or D used."""
    for spine in combinations(range(m+k-2), k-2):
        leaves = sorted(set(range(m+k-2)) - set(spine))
        faces = [tuple(combinations(sorted(spine + pair), k-1))
                 for pair in sorted(combinations(leaves, 2), key=lambda e:e[1])]

        pending = [set().union(*faces[i:]) for i in range(len(faces))]
        seen = set()
        def visit(i, phi):
            if i == len(faces):
                return True
            key = (i, frozenset((f, phi[f]) for f in phi if f in pending[i]))
            if key in seen:
                return False
            seen.add(key)
            for t in T:
                options = dict(zip(faces[i], t))
                if all(phi.get(f, c) == c for f,c in options.items()):
                    if visit(i+1, {**phi, **options}):
                        return True
            return False
        if visit(0, {}):
            return True
    return False


def block(T, m, k=4, sym=False):
    arcs = {}
    for t in T:
        for a,b in combinations(range(k), 2):
            x,y = (k-1-b,t[a]), (k-2-a,t[b])
            if x == y:
                return True
            arcs.setdefault(x,set()).add(y)
            if sym and x[0]!=y[0]:
                arcs.setdefault(y,set()).add(x)
    def clique(S, order):
        if len(S)<order:
            return False
        return order==1 or any(clique(S & arcs.get(x,set()), order-1) for x in S)
    return bool(T) and clique(set().union(*arcs.values(), arcs),m)


def audit():
    expected = [(3,4),(2,4),(1,4),(2,3),(1,3),(1,2)]
    actual = []
    for i,j in combinations(range(4),2):
        faces = list(combinations(range(4),3))
        actual.append(tuple(next(n for n,f in enumerate(faces,1) if x not in f)
                            for x in (j,i)))
    assert actual == expected
    rng = Random(20261226)
    counts = [0,0]
    def check(T,m,k):
        direct = edge_csp(T,m,k)
        assert direct == block(T,m,k) == block(T,m,k,True), (T,m,k)
        counts[direct]+=1
    # Every binary loopless palette, plus every binary singleton.
    binary = list(product(range(2),repeat=4))
    for t in binary:
        check([t],3,4)
    for m in range(3,8):
        for mask in range(4):
            check([t for i,t in enumerate([(0,1,0,1),(1,0,1,0)]) if mask>>i&1],m,4)
    for k,n,m,N in [(4,3,3,350),(4,4,4,250),(4,3,5,130),(4,3,6,40),
                    (4,3,7,20),(3,4,4,80),(5,3,3,80)]:
        universe = list(product(range(n),repeat=k))
        clean = [t for t in universe if all(a!=b for a,b in zip(t,t[1:]))]
        for h in range(N):
            pool = universe if h%9==0 else clean
            check(rng.sample(pool, rng.randrange(1,min(len(pool),13)+1)),m,k)
    assert sum(counts)==986
    print("986 face CSPs vs both block digraphs (k=3,4,5), bad/good:", counts)


def base(r):
    return r**4 - 6*r**3 + 15*r*r - 13*r


def comparison():
    # Signs after clearing denominators for Theorem 1.7. Interpolate each
    # cubic at r=22+s and check its forward differences at s=0.
    cases = [(1,F(5,2),6,2,(1013,49,0,0)), (1,3,6,-1,(787,103,6,0)),
             (2,1,3,1,(5069,484,22,0)), (2,2,3,-1,(52632,8071,782,36))]
    for exponent,c,k,scale,expected in cases:
        row = [scale*(F(base(r),r)*(r+c)**exponent-r**3*(r+c-k)**exponent)
               for r in range(22,26)]
        assert row[0]>0
        for entry in expected:
            assert row[0]==entry>=0
            row = [b-a for a,b in zip(row,row[1:])]
    assert [F(3**4,4**4), F(4*2**2,4**4), F(4*2**2,3*4**4)] == [
        F(81,256),F(1,16),F(1,48)]
    row=[r**3-12*r**2+30*r-26 for r in range(22,26)]
    while row:
        assert row[0]>0
        row=[b-a for a,b in zip(row,row[1:])]
    for k in range(3,13):
        T=[tuple((i+j)%2 for i in range(k)) for j in (0,1)]
        assert not block(T,3,k) and F(len(T),2**k)==F(1,2**(k-1))
    print("Binary construction and Theorem 1.7 comparison for r >= 22 OK")
