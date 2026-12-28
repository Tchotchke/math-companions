"""Exact finite replay. No solver, search log, numerical library or network.
The general degree proof is in the paper. Lean handles the universal
mixing and order lemmas that make the two large graphs feasible to check.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, isqrt


# Exact 13-vertex exclusion for the T2 construction.
#
# Relabel so the T2 order is 0,...,n-1. If every order contains an ordered
# tree, then in each test order we can select an ordered tree and specify
# its seven pair colors in the natural order. All selections must agree
# where they overlap. Conversely a compatible selection defines a T2
# coloring of the union of the selected trees. This equivalence concerns
# the tested orders only.
#
# For any fixed order, coloring a pair 1 exactly when it is long in an edge
# gives an S1 coloring unless some edge has both short pairs long elsewhere.
# Those two other edges are precisely the left and right children of a T2.
# Thus a single order without a tree suffices. Fewer vertices can be padded
# with isolates before applying the 13-vertex calculation.
WORDS = ((2, 1, 3), (4, 2, 5), (6, 3, 7))
# Each (i,j) rotates left by i, then swaps positions j-1 and j if j>0.
SEVEN = ((4, 7), (5, 3), (6, 0), (6, 5), (6, 7), (7, 9), (8, 5))
# A second optional swap is made in the already permuted order.
THIRTEEN = (
    (6, 5, 6), (7, 8, 7), (5, 3, 4), (8, 10, 9), (5, 4, 3), (8, 9, 10),
    (9, 8, 9), (10, 6, 0), (4, 7, 8), (3, 7, 0), (10, 5, 4), (7, 10, 11),
    (5, 7, 6), (8, 8, 0), (7, 11, 10), (10, 6, 7), (10, 7, 8), (7, 10, 5),
    (6, 2, 3), (3, 6, 5), (7, 7, 5), (8, 10, 6), (7, 10, 2), (4, 8, 7),
    (8, 6, 7), (6, 8, 3), (7, 7, 0), (5, 7, 3), (10, 4, 5), (6, 6, 0),
    (7, 10, 0), (5, 7, 0), (6, 2, 0), (7, 11, 0), (6, 3, 0), (7, 8, 0),
    (6, 12, 12), (6, 5, 0), (7, 12, 12),
)
popcount = getattr(int, 'bit_count', lambda x: bin(x).count('1'))


def order(n, i, j, k=0):
    seq = list(range(i, n)) + list(range(i))
    if j:
        seq[j-1], seq[j] = seq[j], seq[j-1]
    if k:
        seq[k-1], seq[k] = seq[k], seq[k-1]
    return tuple(seq)


def fork_edges(u):
    a, b, c, d, e = u
    return ((a, b, c), (a, c, e), (c, d, e))


@lru_cache(None)
def local_witnesses(u):
    """All possible partial pair tables, indexed by relative natural ranks."""
    pairs = [tuple(combinations(sorted(e), 2)) for e in fork_edges(u)]
    result = []
    for words in product(WORDS, repeat=3):
        table = {}
        for keys, word in zip(pairs, words):
            if any(table.get(k, c) != c for k, c in zip(keys, word)):
                break
            table.update(zip(keys, word))
        else:
            assert len(table) == 7
            result.append(tuple(sorted(table.items())))
    return result


def solve(orders):
    """Return a compatible table or None, plus the number of search nodes."""
    ids, clauses, cache = {}, [], {}
    for seq in orders:
        choices = 0
        for u in combinations(seq, 5):
            if u not in cache:
                v = sorted(u)
                bits = 0
                for local in local_witnesses(tuple(map(v.index, u))):
                    row = tuple(((v[i], v[j]), c) for (i, j), c in local)
                    bits |= 1 << ids.setdefault(row, len(ids))
                cache[u] = bits
            choices |= cache[u]
        clauses.append(choices)
    return compatible_selection(list(ids), clauses)


def compatible_selection(rows, clauses):
    """Each clause is a bit mask on the list of partial pair tables."""
    # One bit per partial table. For a pair, track its uses and its uses
    # for each color. Their difference is the set of disagreeing rows.
    uses, colored = {}, {}
    for i, row in enumerate(rows):
        for p, c in row:
            uses[p] = uses.get(p, 0) | (1 << i)
            colored[p, c] = colored.get((p, c), 0) | (1 << i)
    conflicts = []
    for row in rows:
        bad = 0
        for p, c in row:
            bad |= uses[p] & ~colored[p, c]
        conflicts.append(bad)

    nodes = 0

    def search(todo, allowed):
        nonlocal nodes
        nodes += 1
        if not todo:
            return {}
        # Every solution must choose one remaining row in this order.
        size = len(rows) + 1
        for cl in todo:
            bits = cl & allowed
            if not bits:
                return None
            if size == 1:
                continue
            n = popcount(bits)
            if n < size:
                size, options = n, bits
        while options:
            bit = options & -options
            i = bit.bit_length() - 1
            rest = search([cl for cl in todo if not cl & bit], allowed & ~conflicts[i])
            if rest is not None:
                rest.update(rows[i])
                return rest
            # A later branch only needs selections omitting this row.
            # Any selection containing it was covered by the failed branch.
            options ^= bit
            allowed ^= bit
        return None

    return search(clauses, (1 << len(rows)) - 1), nodes


def covered(seq, table):
    # Independent direct check of a positive certificate.
    def edge(e):
        return tuple(table.get(p) for p in combinations(sorted(e), 2)) in WORDS
    return any(all(edge(e) for e in fork_edges(u)) for u in combinations(seq, 5))


def control14():
    # Nine compatible ordered trees. Their union meets every rotation
    # with at most two adjacent swaps, but one more swap beats it.
    patterns = [(5,7,10,11,12), (0,1,4,5,6), (3,4,0,1,13),
                (5,7,9,12,13), (6,7,9,11,13), (8,9,10,11,12),
                (0,3,4,7,8), (0,3,4,5,6), (0,1,2,3,5)]
    tab = {}
    for u in patterns:
        roots = (2, 1, 3) if u == tuple(sorted(u)) else (2, 2, 2)
        for e, b in zip(fork_edges(u), roots):
            for p, col in zip(combinations(sorted(e), 2), WORDS[b-1]):
                assert tab.setdefault(p, col) == col
    assert len({tuple(sorted(e)) for u in patterns for e in fork_edges(u)}) == 22
    assert all(covered(u, tab) and covered(u[::-1], tab) for u in patterns)
    tests = {order(14, i, j, k) for i, j, k in product(range(14), repeat=3)}
    assert len(tests) == 1456
    for seq in tests:
        assert any(tuple(sorted(u, key=seq.index)) in (u, u[::-1]) for u in patterns)
    escape = list(order(14, 1, 6, 5))
    escape[7], escape[8] = escape[8], escape[7]
    assert tuple(escape) not in tests and not covered(escape, tab)


def check_lower():
    if not __debug__:
        raise RuntimeError('Assertions required')
    seqs = [order(12, i, j) for i, j in SEVEN]
    result, small = solve(seqs)
    assert result is None
    # Each of the seven orders matters for this certificate.
    for k in range(len(seqs)):
        reduced = seqs[:k] + seqs[k+1:]
        tab, _ = solve(reduced)
        assert tab is not None and all(covered(s, tab) for s in reduced)
        assert not covered(seqs[k], tab)
    # A single corrupted color destroys the unique natural five-vertex tree.
    five = tuple(range(5))
    tab, _ = solve([five])
    assert covered(five, tab)
    tab[0, 4] = 7
    assert not covered(five, tab)
    # The entire rotation/single-swap family stops distinguishing at 13.
    larger = [order(13, i, j) for i in range(13) for j in range(13)]
    tab, _ = solve(larger)
    assert tab is not None and all(covered(s, tab) for s in larger)
    tests = [order(13, *triple) for triple in THIRTEEN]
    assert len(set(tests)) == 39
    result, nodes = solve(tests)
    assert result is None
    control14()
    print(f'T2 lower bound: n >= 14. At 12: seven orders, {small} nodes. '
          f'At 13: 39 orders, {nodes} nodes. All 1456 two-swap tests at 14 can be covered.')



# A T3-colorable graph on 32 vertices always has an S2 order.
#
# Split the natural order into two blocks of 16. Put the second first.
# In each block independently, permute by a matching of adjacent swaps.
# A crossing T3 would induce such a two-block order on its own nine
# vertices. No such crossing order can carry the required colors.
def match(v):
    if len(v)<2:
        yield v
        return
    for rest in match(v[1:]):
        yield v[:1]+rest
    for rest in match(v[2:]):
        yield (v[1],v[0])+rest


@lru_cache(None)
def local(o):
    """All natural words in the pair positions of the trial order."""
    a,b,c=o
    def at(m,i,j):
        return (2*m,m,2*m+1)[i+j-1]  # 01,02,12
    return tuple((at(m,a,b),at(m,a,c),at(m,b,c)) for m in range(1,8))


def choices(v):
    """All T3 tables supported by some trial-increasing nine vertices."""
    @lru_cache(None)
    def sub(i,k,g):
        # Index partial tables by the color of the pair of endpoints.
        # Each table omits that pair until the parent joins the children.
        if not g:
            return {j:[()] for j in range(1,16)}
        y=defaultdict(list)
        r=2**(g-1)
        for j in range(i+r,k-r+1):
            left,right=sub(i,j,g-1),sub(j,k,g-1)
            x,z,w=v[i],v[j],v[k]
            p=sorted((x,z,w))
            for a,b,c in local(tuple(p.index(t) for t in (x,z,w))):
                if a in left and c in right:
                    extra=(((min(x,z),max(x,z)),a),((min(z,w),max(z,w)),c))
                    for e,f in product(left[a],right[c]):
                        y[b].append(e+f+extra)
        return y
    out=set()
    for i in range(len(v)):
        for j in range(i+8,len(v)):
            ends=tuple(sorted((v[i],v[j])))
            for col,rows in sub(i,j,3).items():
                for row in rows:
                    out.add(tuple(sorted(row+((ends,col),))))
    sub.cache_clear()
    return sorted(out)


def check_quartic_lower():
    # Any restriction of a matching of adjacent swaps is of the same form.
    cross=0
    for i in range(1,9):
        for x,y in product(match(tuple(range(i,9))),match(tuple(range(i)))):
            assert not choices(x+y)
            cross+=1
    assert len(choices(tuple(range(9))))==1
    orders=sorted(match(tuple(range(16))),key=lambda v:sum(a<b for a,b in zip(v,v[1:])))
    indices=[0, 19, 9, 34, 13, 20, 16, 31, 124, 208, 14, 139, 125, 173, 10, 32, 121, 242, 18, 24, 136, 189, 12, 17, 25, 28, 186, 137, 154, 123, 228, 11, 29, 129, 205]
    orders=[orders[i] for i in indices]
    ids,clauses={},[]
    for v in orders:
        bits=0
        for row in choices(v):
            assert len(dict(row))==len(row)==15
            bits |= 1 << ids.setdefault(row,len(ids))
        clauses.append(bits)
    tab,nodes=compatible_selection(list(ids), clauses)
    assert tab is None
    print(f'T3 lower bound: n >= 33. Checked {cross} crossing orders and '
          f'{len(orders)} within-block orders, {nodes} nodes.')



# Exact polynomial arithmetic. Coefficients are in ascending order.
def trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def add(*terms):
    z = [0] * max(map(len, terms))
    for f in terms:
        for i, c in enumerate(f):
            z[i] += c
    return trim(z)


def scale(f, a):
    return trim([a*c for c in f])


def mul(*terms):
    f = [1]
    for g in terms:
        h = [0] * (len(f)+len(g)-1)
        for i, x in enumerate(f):
            for j, y in enumerate(g):
                h[i+j] += x*y
        f = trim(h)
    return f


def derivative(f):
    return trim([i*x for i,x in enumerate(f)][1:])


def evaluate(f, x):
    r = 0
    for c in reversed(f):
        r = c + x*r
    return r


def family(blocks):
    """S=P/Q, A=z²Q, H=A/P. Critical equation U + q D = 0."""
    P, Q = [], [1]
    for n in blocks:
        assert n >= 1
        factor = trim([1,n-1])
        P, Q = add(mul(P,factor),scale(Q,n)), mul(Q,factor)
    A = mul([0,0,1],Q)
    D = add(mul(derivative(A),P),scale(mul(A,derivative(P)),-1))
    U = mul([-2,2],P,P)
    return P,Q,U,D


def primitive(f):
    a = gcd(*f)
    return [i//a for i in f]


def prime(p):
    return p > 1 and all(p%i for i in range(2,isqrt(p)+1))


def rem(f, g, p):
    z = trim([x%p for x in f])
    inv = pow(g[-1],-1,p)
    while len(z) >= len(g):
        a = z[-1]*inv % p
        offset = len(z)-len(g)
        for j,b in enumerate(g):
            z[offset+j] = (z[offset+j]-a*b)%p
        trim(z)
    return z


def coprime(f,g,p):
    f,g = (trim([c%p for c in h]) for h in (f,g))
    while g:
        f,g = g,rem(f,g,p)
    return len(f)==1


def frobenius(a,f,p):
    z, k = [1], p
    while k:
        if k & 1:
            z = rem(mul(z,a),f,p)
        k //= 2
        if k:
            a = rem(mul(a,a),f,p)
    return z


def irreducible(f,p):
    """Any proper factorization has a factor of degree at most d//2.
    All degree-i irreducibles over F_p divide X^(p^i)-X."""
    assert prime(p)
    if not f or f[-1]%p==0:
        return False
    z = [0,1]
    for _ in range((len(f)-1)//2):
        z = frobenius(z,f,p)
        if not coprime(f,add(z,[0,-1]),p):
            return False
    return len(f)>1


def sizes(d):
    assert d>=2
    m=(d+1)//2
    start=1 if d%2 else 2
    return list(reversed(range(start,start+m)))



GRAPHS = {1:(7,12,[2,0,4,1,3]), 2:(17,11,[0,8,4,2,6,1,3,5,7])}


@lru_cache(None)
def field_parameters(h):
    """Theorem D at any height, including the general versions for h=1,2."""
    if not isinstance(h, int) or h < 1:
        raise ValueError("Expected a positive integer height")
    k = 2**(h+1) + 1
    p = next(n for n in range(8*k+1, 16*k, 2) if prime(n))
    return p, 8


def digits(x,p,d):
    assert 0 <= x < p**d
    return tuple((x//p**i)%p for i in range(d))


def dot(x,y,p):
    return sum(a*b for a,b in zip(x,y))%p


def edge(h,i,j,k,*,general=False):
    """Use the smaller graphs at heights 1,2 unless general=True."""
    i,j,k=sorted((i,j,k))
    p,d=field_parameters(h) if general or h not in GRAPHS else GRAPHS[h][:2]
    x,y,z=(digits(u,p,d) for u in (i,j,k))
    b=1+dot(x,z,p)
    return (i<j<k and b<2**(h+1) and 1+dot(x,y,p)==2*b
            and 1+dot(y,z,p)==2*b+1)


def edges(h,vertices=None,*,general=False):
    """Generate the edge list on a chosen subset, or stream the full list.
    The latter is defined for completeness and is impractical to exhaust.
    """
    p,d=field_parameters(h) if general or h not in GRAPHS else GRAPHS[h][:2]
    vertices=range(p**d) if vertices is None else sorted(set(vertices))
    for k in vertices:
        for j in vertices:
            if j>=k:
                break
            for i in vertices:
                if i>=j:
                    break
                if edge(h,i,j,k,general=general):
                    yield i,j,k


def tree(k):
    pairs, triples = {}, []
    def attach(i,j,b):
        pairs[i,j]=b
        if j>i+1:
            m=(i+j)//2
            triples.append((i,m,j))
            attach(i,m,2*b)
            attach(m,j,2*b+1)
    attach(0,k-1,1)
    return pairs,triples


def check_general_fields():
    """Finite instances of the all-height argument in Section 9."""
    for h in range(1, 14):
        s = h+1
        k = 2**s + 1
        p, d = field_parameters(h)
        M = p**d
        t = (M-1)//(5*k*k)
        assert 8*k < p < 16*k and d == 8
        assert prime(p) and not any(prime(n) for n in range(8*k+1, p))
        assert 5*k*k*t < M <= 6*k*k*t
        assert p**4 > 4096*k**4 > 576*k**4*(4 + Q(2*s, p))
        assert t*t > 16*p**3*M*(4*p + 2*s) > 4*(s+1)*p*p*M
        # The three inner products in pair order are 1, 0, 2.
        assert edge(h, 1, p+1, 2*p, general=True)
        assert not edge(h, 1, p+1, 3*p, general=True)
        pairs, triples = tree(k)
        assert sorted(pairs.values()) == list(range(1, 2*k-2)) and 2*k-3 <= p
        neighbors = [set() for _ in range(k)]
        for i, j in pairs:
            neighbors[i].add(j)
            neighbors[j].add(i)
        # Sort by interval length to visit the midpoint levels in order.
        order = [0, k-1] + [j for i,j,l in sorted(triples, key=lambda e: e[0]-e[2])]
        assert sorted(order) == list(range(k))
        assert len(neighbors[0]) == s+1 and pairs[0, k-1] == 1
        seen = set()
        for x in order:
            assert len(neighbors[x]) <= 2*s
            assert len(neighbors[x] & seen) == min(2, len(seen))
            future = neighbors[x] - seen
            if seen:  # All remaining prescribed inner products are nonzero.
                assert all(pairs[min(x,y), max(x,y)] > 1 for y in future)
            prior = [len(neighbors[y] & seen) for y in future]
            assert all(n <= 1 for n in prior) and sum(prior) <= 2
            seen.add(x)
    print('Dimension 8: selection bounds and tree order at heights 1–13 pass.')


def height(order, triples):
    pos={x:i for i,x in enumerate(order)}
    pairs={(i,j):0 for i,j in combinations(range(len(order)),2)}
    for i,j,k in sorted((sorted(pos[x] for x in e) for e in triples),key=lambda u:u[2]-u[0]):
        pairs[i,k]=max(pairs[i,k],1+min(pairs[i,j],pairs[j,k]))
    return max(pairs.values(),default=0)


def viable(p,d,k,order,pairs):
    N=p**d
    t=(N-1)//(5*k*k)
    if sorted(order)!=list(range(k)) or not 0<5*k*k*t<N:
        return False
    B=[t]*k
    for a,i in enumerate(order):
        future=[j for j in order[a+1:] if tuple(sorted((i,j))) in pairs]
        if len(future)>4 or B[i]<=0:
            return False
        if future:
            # pickOne for one target. pick uses four targets, padding with repeats.
            mult=1 if len(future)==1 else 4
            if B[i]*min(B[j] for j in future)<=mult*4*p*p*N:
                return False
            for j in future:
                B[j]//=2*p
    return True


def check_graph(h):
    p,d,order=GRAPHS[h]
    k=2**(h+1)+1
    pairs,T=tree(k)
    assert prime(p) and len(T)==k-2 and sorted(pairs.values())==list(range(1,2*k-2))
    assert all((pairs[i,j],pairs[j,l])==(2*pairs[i,l],2*pairs[i,l]+1) for i,j,l in T)
    assert viable(p,d,k,order,pairs)
    assert not viable(p,d-1,k,order,pairs)
    # Unit triangular coordinates solve for all earlier dot products.
    # The most significant digit fixes increasing vertex labels.
    v=[]
    for j in range(k):
        x=[0]*d
        x[-1],x[j]=j,1
        for i,y in enumerate(v):
            x[i]=(pairs.get((i,j),1)-1-dot(y,x,p))%p
        v.append(x)
    labels=[sum(a*p**i for i,a in enumerate(x)) for x in v]
    assert labels==sorted(set(labels))
    E=list(edges(h,labels))
    assert all(tuple(labels[i] for i in e) in E for e in T)
    assert height(labels,E)==height(labels[::-1],E)==h+1
    assert all(edge(h,*w) for e in E for w in permutations(e))
    assert not edge(h,0,0,1)
    for j in range(len(T)):
        assert height(range(k),T[:j]+T[j+1:])<=h
    assert height([0,2,1,*range(3,k)],T)<=h
    print(f'F{h}: p={p}, dimension={d}, n={p**d}, selection inequalities pass. '
          f'Concrete ordered subgraph on {labels}.')


def check_variance():
    # Independent exhaustive control for the integer identity used by mixing.
    p=3
    X=list(product(range(p),repeat=2))
    for mask in range(1<<len(X)):
        B=[x for i,x in enumerate(X) if mask>>i&1]
        b=len(B)
        rows=[[sum(dot(x,y,p)==c for y in B) for c in range(p)] for x in X]
        assert sum((p*a-b)**2 for row in rows for a in row)==b*(p*p-p)*len(X)
        # Scalar multiplication permutes the ambient space for nonzero targets.
        variance = [sum((p*row[c]-b)**2 for row in rows) for c in range(1,p)]
        assert len(set(variance)) == 1 and variance[0] <= p*len(X)*b
        for c in range(p):
            assert sum(2*p*row[c]<b for row in rows)*b<=4*p*p*len(X)
            if c:
                assert sum(2*p*row[c]<b for row in rows)*b <= 4*p*len(X)
    # A high mass x and top mass y give x-x³+x²y-y³.
    for i in range(9):
        for j in range(i+1):
            x,y=Q(i,8),Q(j,8)
            w=(1-x,x-y,y)
            assert sum(w[a]*w[b]*w[c] for a,b,c in product(range(3),repeat=3)
                       if min(a,c)<b)==x-x**3+x*x*y-y**3
    # Eliminating a1 from a1²=4/27, a1=1-4/(27a2²).
    assert add(mul([-4,0,27],[-4,0,27]),[0,0,0,0,-108])==[16,0,-216,0,621]
    # The monic even quartic has nonsquare constant and nonsquare discriminant in X².
    for q in [Q(3),Q(16,621),Q(216**2-4*621*16,621**2)]:
        assert isqrt(q.numerator)**2!=q.numerator or isqrt(q.denominator)**2!=q.denominator


def sym(word):
    pair=dict(zip(combinations(range(3),2),word))
    def get(a,b):
        return pair[min(a,b),max(a,b)],int(a>b)
    return {(get(x,y),get(x,z),get(y,z)) for x,y,z in permutations(range(3))}


def gadget(s):
    return ((1,0,2),(3,1,4),(5,3,6),(7,4 if s else 5,8))


def tree_map(T,U):
    """Bottom-up feasibility on one binary tree, root 0."""
    children={b:(a,c) for a,b,c in T}
    colors=set(x for w in U for x in w)
    def possible(b):
        if b not in children:
            return colors
        l,r=map(possible,children[b])
        return {y for x,y,z in U if x in l and z in r}
    return bool(possible(0))


def block_palette(q,blocks):
    starts=list(range(q))
    for size in blocks:
        starts.extend([len(starts)]*size)
    n=len(starts)
    return starts,{(a,b,c) for a,b,c in product(range(n),repeat=3)
                   if a<b and (b<q or c<q or a<starts[b])}


def dual(q,starts,T,colors):
    L=[set(colors)]
    for i,s in enumerate(starts):
        A={b for a,b,c in T if a in L[i] or i>=q and a in L[s] and c in L[q]}
        assert A<=L[-1]
        L.append(A)
    if L[-1]:
        return None
    return {x:sum(x in U for U in L[1:]) for x in colors}


def check_cubic():
    starts,P=block_palette(1,[2,1])
    assert P=={(a,b,c) for a,b,c in product(range(4),repeat=3)
               if a<b and ((a,b)!=(1,2) or c==0)}
    assert len(P)==21
    for s in range(2):
        assert not tree_map(gadget(s),P)
        assert tree_map(gadget(s),P|{(0,0,0)})
    Qs=[gadget(s)+tuple(tuple(x+9 for x in w[::-1]) for w in gadget(t))
        for s,t in product(range(2),repeat=2)]
    for T in Qs:
        for U in Qs:
            # Construct the diagonal component to a symmetrized factor.
            words=sym(U[0])
            assert len(words)==6
            mids={b:(a,c) for a,b,c in words}
            assert set(mids)==set(product(U[0],range(2)))
            f={0:min(mids),9:min(mids)}
            for a,b,c in T:
                assert b in f and a not in f and c not in f
                f[a],f[c]=mids[f[b]]
            assert all(tuple(map(f.get,w)) in words for w in T)
    # Negative control. Identity alone lacks the symmetrization property.
    assert not tree_map(gadget(0),[Qs[0][0]])
    words=list(product(range(2),repeat=3))
    for mask in range(256):
        T={w for i,w in enumerate(words) if mask>>i&1}
        f=dual(1,starts,T,range(2))
        assert (f is None)==any(tree_map(gadget(s),T) for s in range(2))
        assert (f is not None)==any(all(tuple(g[i] for i in w) in P for w in T)
                                      for g in product(range(4),repeat=2))
        if f is not None:
            assert all(tuple(map(f.get,w)) in P for w in T)
    # Cubic value identity after clearing (3+t)^3.
    A,B=[0,3,-1,-1],[3,1]
    L=[-117,288,152,4]
    crit=[-9,6,10,2]
    assert add(mul(derivative(A),B),scale(mul(A,derivative(B)),-1))==scale(crit,-1)
    assert evaluate(crit,0)<0<evaluate(crit,1) and irreducible(L,5)
    poly=add(*(scale(mul(*([A]*i+[B]*(3-i))),c) for i,c in enumerate(L)))
    while len(poly)>=len(crit):
        assert poly[-1]%crit[-1]==0
        poly=add(poly,[0]*(len(poly)-len(crit))+scale(crit,-poly[-1]//crit[-1]))
    assert not poly
    print('Cubic: all mixed maps, duality on 256 binary palettes and value polynomial pass.')


# Prime witnesses for q=1, in order from degree 2 to degree 30.
PRIMES=(11,5,11,53,73,11,71,11,29,29,11,19,11,167,89,43,19,41,163,13,
        103,19,37,43,271,19,29,43,653)


def check_parameters():
    _,_,U,D=family([2,1])
    assert U==[-18,6,10,2] and D==[0,6,10,2]
    exceptional=set()
    for a,b in product(range(-9,10),range(1,19)):
        u=a*(a*a+5*a*b+3*b*b)
        if u>0 and 9%u==0 and 9*b**3>u:
            exceptional.add((9*b**3//u-1,a,b))
    assert exceptional=={(8,-1,1),(63,-3,4)}
    for q,L,R in [(8,[1,1],[-1,4,1]),(63,[3,4],[-3,68,16])]:
        assert primitive(add(U,scale(D,q)))==mul(L,R)
        disc=R[1]**2-4*R[0]*R[2]
        assert isqrt(disc)**2!=disc
    print('Cubic family: only q=8,63 have a rational critical root. Both optima have degree two.')


def check_degrees():
    assert len(PRIMES)==29
    for d,p in enumerate(PRIMES,2):
        blocks=sizes(d)
        P,Q0,U,D=family(blocks)
        f=primitive(add(U,D))
        assert len(P)==(d+1)//2 and len(D)==len(f)==d+1
        assert evaluate(f,0)<0<evaluate(f,1)
        assert irreducible(f,p)
        if d==3:
            assert f==[-9,6,10,2]
        # Compare reciprocal sum and compressed objective to actual words.
        z=Q(3,7)
        S=sum(n/(1+(n-1)*z) for n in blocks)
        assert evaluate(P,z)==S*evaluate(Q0,z)
        for q in (1,3):
            v=[(1-z)/q]*q
            for n in blocks:
                v.extend([z/(1+(n-1)*z)/S]*n)
            assert sum(v)==1
            # Aggregate the c-position explicitly before summing (a,b).
            starts=list(range(q))
            for n in blocks:
                starts.extend([len(starts)]*n)
            mass=sum(v[a]*v[b]*((1-z) if b>=q and a>=starts[b] else 1)
                     for a,b in combinations(range(len(v)),2))
            assert 2*mass==1-(1-z)**2/q-z*z/S
            if d<=8:
                J,T=block_palette(q,blocks)
                assert mass==sum(v[a]*v[b]*v[c] for a,b,c in T)
                assert dual(q,J,T,range(len(v)))==dict(enumerate(range(len(v))))
    assert not irreducible([-1,0,1],5)
    assert not irreducible([1,1,5],5)
    # Repeating a block size creates a common factor and ruins the generic degree.
    P,Q0,U,D=family([2,2])
    assert not coprime(U,D,101)
    print('Degrees 2 through 30: q=1. All 29 critical polynomials irreducible modulo witness primes.')


def trial(n,h,seed):
    """Deterministic greedy completion of planted, overlapping trees."""
    # Park-Miller generator with integer-only range reduction.
    def draw(m):
        nonlocal seed
        seed=seed*16807%2147483647
        return seed%m
    def shuffled(A):
        A=list(A)
        for i in range(len(A)-1,0,-1):
            j=draw(i+1)
            A[i],A[j]=A[j],A[i]
        return A
    m=2**(h+1)
    P={}
    def put(i,j,k,b=0):
        a=P.get((i,j),0)
        c=P.get((j,k),0)
        t=b or P.get((i,k),0) or a//2 or c//2 or 1+draw(m-1)
        if 0<t<m and a in (0,2*t) and c in (0,2*t+1) and P.get((i,k),t)==t:
            P[i,j],P[i,k],P[j,k]=2*t,t,2*t+1
    pairs,T=tree(m+1)
    for i in shuffled(range(n-m)):
        u=sorted(shuffled(range(i,min(n,i+m+1+draw(4))))[:m+1])
        for a,b,c in T:
            put(u[a],u[b],u[c],pairs[a,c])
    for e in shuffled(combinations(range(n),3)):
        put(*e)
    E=[]
    for i,j,k in combinations(range(n),3):
        b=P.get((i,k),0)
        if 0<b<m and P.get((i,j))==2*b and P.get((j,k))==2*b+1:
            E.append((i,j,k))
    return E


ESCAPES = (
    (1, 1449, '20145y389Icjbk67dhufimpltvFwqoTnGORAPsQBDNHSLMzKECJgrxea'),
    (2, 1305, 'xquEKSTGPMmzBNIHCJQDvywtkhf9OocRFsga306rdpjl4ebA5nL2718i'),
    (3, 1350, 'zoICMhNORQTPpL7BSyJHDuEwqrK3GaAFktc4g59vb8dml2fs01xeijn6'),
    (4, 1329, 'xe1pfb37c5o240jg9nuDavht8EikylPsKAINSJTmzrQOLCRH6wMFdGqB'),
    (5, 1381, '61dbC4t0n8329jh5ckiafqvemouFlxswyEGHAzKDJOQPTILgRNMpSB7r'),
    (6, 1422, 'o36410j8khimgd2l9rxnywHaqbFtpCDsGRvINTASJeBKEQPOMz7ufLc5'),
    (7, 1427, '02138jdstc5l476a9byeriJopKhgnACHQBwRFzDIGENSxMOTqvumkLPf'),
    (8, 1489, '012435678shramctCK9beGgTHlJAjEBzPQwNIDSyxOpvLFMRioqfundk'),
    (9, 1403, 'wsCBDhSNKPEI7vTOg6RLlAyHQJFGunaeqkMmf3ij12940o5c8pdbrztx'),
    (10, 1374, 'xnbCt1ho0p7f89i4Bga3cjmrewDM2dyz5L6KOkSPRlITGNJvHFuqAQEs'),
)
def check_trials():
    alphabet='0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
    assert len(ESCAPES)==10
    for seed,count,s in ESCAPES:
        o=[alphabet.index(x) for x in s]
        assert sorted(o)==list(range(56))
        E=trial(56,1,seed)
        assert len(E)==count and height(range(56),E)==2 and height(o,E)<=1
    counts=[1095,1073,1128,1051,1130,1085,1038,1069,1014,1058]
    for seed,count in enumerate(counts,1):
        E=trial(60,2,seed)
        assert len(E)==count and height(range(60),E)==3
        assert height([i^1 for i in range(60)],E)<=2
    print('Escape controls: 10 T2 completions on 56 vertices, 10 T3 completions on 60.')


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    check_lower()
    check_graph(1)
    check_graph(2)
    check_general_fields()
    check_variance()
    check_cubic()
    check_parameters()
    check_degrees()
    check_trials()
    check_quartic_lower()
    print('PASS: exact finite checks and negative controls.')


if __name__=='__main__':
    main()
