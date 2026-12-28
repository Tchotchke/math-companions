"""Standalone exact checks. A palette is its set of words on the used colors."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import isqrt

def rev(P):
    return {w[::-1] for w in P}

def union(*Ps):
    return {tuple((i,c) for c in w) for i,P in enumerate(Ps) for w in P}

def times(*Ps):
    return {tuple(zip(*ws)) for ws in product(*Ps)}

PAIRS = ((0,1),(0,2),(1,2))
def sym(P):
    T = set()
    for w in P:
        for p in permutations(range(3)):
            T.add(tuple((w[PAIRS.index(tuple(sorted((p[i],p[j]))))], int(p[i]>p[j]))
                        for i,j in PAIRS))
    # LSWZ, deletion order, translated on both input and output.
    U = {tuple((w[p[i]], int(p[(i+1)%3] > p[(i+2)%3]) ^ (i==1))
               for i in range(3)) for w in rev(P) for p in permutations(range(3))}
    assert T == rev(U)
    return T

def valid(P,R,m):
    return all(all(c in m for c in w) and tuple(m[c] for c in w) in R for w in P)

def hom(P,R):
    """Complete finite CSP. Drop unused colors (target assumed nonempty)."""
    if not P: return {}
    if not R: return None
    # Keep only target rows consistent with equalities inside each source word.
    rows = {w:[t for t in R if all(w[i]!=w[j] or t[i]==t[j] for i,j in PAIRS)] for w in P}
    C = set().union(*R)
    def search(D):
        change = True
        while change:
            change = False
            for w,ts in rows.items():
                good = [t for t in ts if all(x in D[c] for c,x in zip(w,t))]
                if not good: return None
                for c,s in zip(w,zip(*good)):
                    if len(set(s))<len(D[c]):
                        D[c] = set(s)
                        change = True
        branch = [c for c in D if len(D[c])>1]
        if not branch:
            m = {c:next(iter(d)) for c,d in D.items()}
            assert valid(P,R,m)
            return m
        c = min(branch,key=lambda c:len(D[c]))
        for v in D[c]:
            m = search({**D,c:{v}})
            if m is not None: return m
        return None
    return search({c:C for w in P for c in w})

def path(sides):
    T = {(-1,0,-2)}
    for k,side in enumerate(sides,1):
        w = (k-1,k,-2-k)
        T.add(w if side==1 else w[::-1])
    return T

def original(r):
    return {(i,j,0) for j in range(1,r+1) for i in range(j)}

def symmetric(r):
    return {(i,j,k) for j in range(1,r+1) for i in range(j) for k in range(j)}

def products(P,Qs):
    for i,Q in enumerate(Qs):
        R = times(Q,*(sym(B) for j,B in enumerate(Qs) if i!=j))
        yield len(R),hom(R,P),hom(R,rev(P))

# Vertices are 1,...,17. Row i gives all (j,k) with i<j<k and ijk an edge.
ROWS = {
    1: [(3, 7), (3, 9), (3, 14), (4, 11), (5, 11), (6, 7), (6, 9), (6, 14), (7, 17), (8, 9), (8, 10), (8, 16), (9, 11), (9, 15), (10, 11), (10, 13), (10, 15), (12, 13), (12, 15), (12, 17), (14, 15), (14, 17), (16, 17)],
    2: [(3, 9), (3, 14), (4, 5), (4, 13), (5, 12), (6, 12), (6, 15), (7, 13), (7, 14), (8, 9), (8, 10), (9, 12), (9, 15), (9, 16), (10, 15), (11, 12), (11, 15), (13, 15), (13, 17), (14, 15), (14, 16), (14, 17)],
    3: [(4, 5), (4, 13), (5, 11), (5, 12), (6, 11), (6, 12), (8, 10), (8, 16), (10, 11), (13, 17), (15, 17), (16, 17)],
    4: [(6, 8), (6, 9), (6, 14), (7, 14), (9, 16), (10, 14), (12, 17), (14, 16), (14, 17), (15, 16), (15, 17)],
    5: [(6, 7), (6, 9), (6, 14), (7, 17), (8, 9), (8, 10), (8, 16), (9, 15), (10, 15), (13, 14), (13, 16), (14, 15), (14, 17), (16, 17)],
    6: [(10, 16), (10, 17)],
    7: [(8, 9), (8, 10), (8, 16), (9, 12), (9, 15), (10, 15), (11, 12), (11, 15)],
    8: [(11, 15), (12, 15), (12, 17), (13, 15), (13, 17), (14, 15), (14, 17)],
    9: [(10, 14), (13, 17), (14, 17)],
    10: [(12, 16)],
    11: [(13, 14), (13, 16), (14, 17), (16, 17)],
}
V = tuple(range(1,18))
EDGES = sorted((i,j,k) for i,row in ROWS.items() for j,k in row)
B = (1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,6,17)
G1,G2 = path([3]),path([1,1])
Q11,Q12,Q21,Q22 = QS = [union(g,rev(h)) for g,h in product((G1,G2),repeat=2)]

# Digits index the sorted used colors of Q11 and G2 respectively, from 0.
# Entries are on unordered pairs in lexicographic order, including unused pairs.

A_DIGITS = "0688686889898989668866888988999688767899878897668865878899686885568989777055075446888977985778888979655885595257533568589505157575555555"
B_DIGITS = "0344543445454545334633444544555346232455424452534431424455543441134545111500010103444522541224444525311441151312146134145101212121111111"

def edge_words(edges,order):
    return {tuple(tuple(sorted(p)) for p in combinations(sorted(e,key=order.index),2))
            for e in edges}

def coloring_ok(edges,order,P,m):
    return (tuple(sorted(order))==V and set(m)==set(combinations(V,2))
            and set(m.values())<=set().union(*P) and valid(edge_words(edges,order),P,m))

def certificates():
    def decode(P,digits):
        C=sorted(set().union(*P))
        assert len(digits)==136
        return dict(zip(combinations(V,2),(C[int(d)] for d in digits)))
    Amap,base=decode(Q11,A_DIGITS),decode(G2,B_DIGITS)
    assert coloring_ok(EDGES,B,G2,base)
    first={p:(0,c) for p,c in base.items()}
    second={p:(1,c) for p,c in base.items()}
    return [(V,Amap),(B[::-1],second),(B,first),(B,first)]

def constraints(V,E):
    # Positive literal l(i,j) asserts i precedes j, negative is its opposite.
    ids={e:k for k,e in enumerate(combinations(V,2),1)}
    def l(i,j):
        return ids[i,j] if i<j else -ids[j,i]
    for i,j,k in combinations(V,3):
        cyc=(l(i,j),l(j,k),l(k,i))
        yield cyc
        yield tuple(-p for p in cyc)
    L={(i,j):set() for i,j in permutations(V,2)}
    for e in E:
        for i,j,k in permutations(e):
            L[i,j].add(k)
    for i,j in permutations(V,2):
        # Edges aij, ibj forbid a<i<b<j (ij in positions 3 and 2).
        for a,b in permutations(sorted(L[i,j]),2):
            yield l(i,a),l(b,i),l(j,b)
        # Edges ijk, ikt, itu forbid i<j<k<t<u (three strict increases).
        for k in sorted(L[i,j]):
            for t in sorted(L[i,k]-{j}):
                for u in sorted(L[i,t]-{j,k}):
                    yield l(j,i),l(k,j),l(t,k),l(u,t)

def orders(V,E):
    """DPLL with unit propagation. Bit i tracks clause i in each mask."""
    clauses=list(constraints(V,E))
    m=len(V)*(len(V)-1)//2
    occur=[0]*(2*m+1)  # negative indices encode negative literals
    lengths=[0]*5
    for i,clause in enumerate(clauses):
        lengths[len(clause)] |= 1 << i
        for p in clause:
            occur[p] |= 1 << i
    nodes=0
    # At entry there are no unit clauses. Each mask groups unsatisfied
    # clauses by the number of literals still undecided.
    def visit(S,p,two,three,four):
        one=0
        nonlocal nodes
        nodes+=1
        while p:
            S.add(p)
            # Satisfy clauses containing p and shorten those containing -p.
            pos,neg=occur[p],occur[-p]
            if one & neg:
                return None
            same=~(pos|neg)
            one=(one & same) | (two & neg)
            two=(two & same) | (three & neg)
            three=(three & same) | (four & neg)
            four &= same
            if not one:
                break
            clause=clauses[one.bit_length()-1]
            p=next(q for q in clause if -q not in S)
        if not (two|three|four):
            return S
        # Score only unassigned literals, with the weights of Lemma 6.
        counts=[0]*(2*m+1)
        for mask,weight in ((two,36),(three,6),(four,1)):
            while mask:
                i=mask.bit_length()-1
                mask ^= 1 << i
                for q in clauses[i]:
                    if -q not in S:
                        counts[q]+=weight
        p=max(range(1,m+1),key=lambda p:(counts[p]+1)*(counts[-p]+1))
        left=visit(S.copy(),p,two,three,four)
        if left is not None:
            return left
        return visit(S,-p,two,three,four)
    return visit(set(),0,*lengths[2:]),nodes,len(clauses)

def graph_tests():
    assert len(EDGES)==len(set(EDGES))==107
    assert all(1<=i<j<k<=17 for i,j,k in EDGES)
    cert=certificates()
    for Q,(order,m) in zip(QS,cert):
        assert coloring_ok(EDGES,order,Q,m)
    # Corrupt an edge by using a constant color on all three pairs.
    order,m=cert[0]
    bad=dict(m)
    for p in combinations(EDGES[0],2):
        bad[p]=m[EDGES[0][:2]]
    assert not coloring_ok(EDGES,order,Q11,bad)
    # Remove the three exceptional edges. The remaining graph has a P2 coloring.
    H=[e for e in EDGES if m[e[:2]][0]==1]
    assert set(EDGES)-set(H)=={(6,10,16),(6,10,17),(10,12,16)}
    assert hom(edge_words(H,V),original(2)) is not None
    assert orders(V,H)[0] is not None
    outcome,nodes,nclauses=orders(V,EDGES)
    assert outcome is None
    print(f'F on [17], 107 edges: all four Q colorings valid; no P2 order '
          f'({nclauses} clauses, {nodes} search nodes).')
    print('Controls: corrupted coloring rejected, 104-edge subgraph confirmed colorable.')

def fork_palette(h):
    return {(a,b,c) for a,b,c in product(range(h+1),repeat=3) if min(a,c)<b}

def tree(levels):
    # Recursively bisect an interval. Colors are the intervals themselves.
    def rec(a,c):
        if c-a==1:
            return set()
        b=(a+c)//2
        return {(a,b,c)} | rec(a,b) | rec(b,c)
    E=rec(0,2**levels)
    return edge_words(E,tuple(range(2**levels+1)))

def palette_tests():
    P=original(2)
    assert hom(G1,P) is None and hom(G2,P) is None
    assert hom(G2,sym(Q11)) is not None
    assert hom(G2,{(1,1,0)}) is not None  # repeated loop
    assert hom({(0,0,1)},P) is None
    for i,(n,a,b) in enumerate(products(P,QS)):
        assert a is None and b is None
        print(f'Q{1+i//2}{1+i%2} mixed product, {n} triples: both maps excluded.')
    # An intentionally bad E1 family. Projection to the first factor works.
    _,a,_=next(products(P,[P,G1]))
    assert a is not None
    assert valid(times(P,sym(G1)),P,a)
    assert hom(G1,rev(P)) is not None  # dropping the reversed target is unsound
    S=symmetric(2)
    assert S==rev(S) and hom(G2,S) is None
    print('G2 maps to sym(Q11); loop accepted, false E1 rejected.')

def quadratic(r):
    # Represent a+b sqrt(D) by (a,b), even for the square control.
    D=3*r*r+1
    def mul(u,v):
        a,b=u
        c,d=v
        return a*c+D*b*d,a*d+b*c
    def lin(*terms):
        return tuple(sum(k*v[i] for k,v in terms) for i in range(2))
    one=(F(1),F(0))
    y=(F(3*r+1,3*(r+1)),F(-1,3*(r+1)))
    c=F(r+1,2*r)
    x=lin((1,one),(-1,y))
    y2=mul(y,y)
    assert 0<D<(3*r+1)**2  # 0 < y < 1
    assert lin((1,one),(-2*(1+c),y),(3*c,y2))==(0,0)
    value=mul(mul(x,y),lin((1,one),(-c,y)))
    w=[x]+[lin((F(1,r),y))]*r
    assert value==lin(*[(1,mul(w[i],mul(w[j],w[k]))) for i,j,k in original(r)])
    assert value[1]==F(D,27*r*(r+1)**2)
    return D,value

def arithmetic_tests():
    assert quadratic(2)==(13,(F(35,486),F(13,486)))
    D,(a,b)=quadratic(4)
    assert isqrt(D)**2==D and a+b*isqrt(D)==F(9,50)
    for r in range(2,42):
        D,(a,b)=quadratic(r)
        if r%2: assert D%8==4
        if r%5 in (2,3): assert D%5==3
    print('Original optimum (35 + 13 sqrt(13))/486. Rational control r=4: 9/50.')

def poly_mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            c[i+j]+=u*v
    return c

def tower_tests():
    from math import comb
    # p_h(t)=(27t^2)^d p_{h-1}(1-4/(27t^2)), in ascending order.
    p=[0,1]
    v=F(0)
    for h in range(1,9):
        d=len(p)-1
        q=[0]*(2*d+1)
        for i,a in enumerate(p):
            for j in range(i+1):
                q[2*(d-j)]+=a*comb(i,j)*(-4)**j*27**(d-j)
        def v3(a):
            assert a
            s=0
            while a%3==0:
                a//=3
                s+=1
            return s
        v=(-3-v)/2
        assert v.denominator==2*d and -3<v<0
        base=v3(q[0])
        assert v3(q[-1])+2*d*v==base
        assert all(v3(a)+i*v>=base for i,a in enumerate(q) if a)
        p=[a//(3**base) for a in q]
        if h==2: assert p==[16,0,-216,0,621]
        if h<=5:
            T=fork_palette(h)
            assert rev(T)==T
            assert hom(tree(h+1),T) is None
            # A height h tree maps by remaining height of each interval.
            depth={p:(p[1]-p[0]).bit_length()-1 for w in tree(h) for p in w}
            assert valid(tree(h),T,depth)
            # Check every monomial by testing the ordered coefficient at (a,b,c).
            # y=sum_{j>=1} p_j.  L_h=y-y^3+y^3 L_{h-1}(conditional masses).
            U=fork_palette(h-1)
            for a,b,c in product(range(h+1),repeat=3):
                assert ((a,b,c) in T)==(int(b>0)-int(min(a,b,c)>0)
                                        +int((a-1,b-1,c-1) in U))
    # Max of y - y^3/(3z^2) at z: the gap times 3z^2 is (y-z)^2(y+2z).
    assert poly_mul([1,-2,1],[2,1])==[2,-3,0,1]
    assert F(4,27)/(1-F(4,27))**2==F(108,529)
    print('Symmetric fork: exact quartic 621t^4-216t^2+16; '
          'valuation and polynomial checks through degree 256.')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions are required. Run ./verify.sh')
    graph_tests()
    arithmetic_tests()
    tower_tests()
    palette_tests()
    print('All finite checks passed.')
