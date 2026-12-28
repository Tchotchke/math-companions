#!/usr/bin/env python3
"""Affine seeds, cyclic cohorts, and two finite binary-tree expansions."""
from fractions import Fraction as F
from itertools import combinations as choose, product
from math import comb, factorial

if not __debug__:
    raise RuntimeError("assertions required")

REFERENCE = F(1191928274589222952489263288462571074247,
         70312500000000000000000000000000000000)
SID = F(4238804, 250047)
M, B = 84645, 59984
D, G = 96, 2**72
DIGITS = range(8)
PLANES = {q for q in choose(DIGITS, 4) if q[0] ^ q[1] ^ q[2] ^ q[3] == 0}


def trunc(x, places=23):
    a, b = divmod((x * 10**places).__floor__(), 10**places)
    return f'{a}.{b:0{places}d}'


def capacity():
    """All support states of a seed, tree production, slot and blowup."""
    assert len(PLANES) == 14
    sizes = []
    for mask in range(256):
        s = [x for x in DIGITS if mask >> x & 1]
        if not any(q in PLANES for q in choose(s, 4)):
            sizes.append(len(s))
    assert max(sizes) == 4 and len(sizes) == 149
    # Occupied leaves = indicator of nonempty subtree + active branch nodes.
    # Verify all productions after subtracting the child branch counts.
    for l, r in product(range(2), repeat=2):
        assert l+r == (l | r) + (l & r)
    # Two DISTINCT nodes in one slot have disjoint supports (checked below).
    # Occupancies in their respective children, reduced to zero or positive.
    for a, b, c, d in product(range(2), repeat=4):
        if not all((a,b,c,d)):           # no transversal edge
            assert a*b + c*d <= 1
    # Leaf blowup. A single nonempty leaf holds <=3. For multiple leaves,
    # every pair forbids both 3+1 orientations and 2+2. Thus sum excess <=1.
    for x,y in product(range(1,4), repeat=2):
        if not (x>=3 or y>=3 or (x>=2 and y>=2)):
            assert (x-1)+(y-1) <= 1
    # Ordered tuple coefficients of the final three rules.
    shapes = {partition: 0 for partition in [(4,), (3,1), (2,2), (1,1,1,1)]}
    for pattern in shapes:
        shapes[pattern] = sum(all(word.count(i)==n for i,n in enumerate(pattern))
                              for word in product(range(len(pattern)),repeat=4))
    assert list(shapes.values()) == [1,4,6,factorial(4)]
    return 4


def balance(m,b,d,explicit=False):
    """Loads per slot in one cohort, in units of leaf pairs.
    At round j each previous unit becomes four new units. Top up to
    floor/ceiling of the new mean, using exactly 8*m*2^j fresh nodes.
    """
    assert 0 < b <= 2*m and d>=1
    low = rem = ss = 0
    rows = []
    for j in range(d):
        count = 8*m*2**j
        total = 4*(b*low+rem)+count
        new, r = divmod(total,b)
        assert new >= 4*(low+bool(rem))
        assert b*(new-4*low)+r-4*rem == count
        if explicit:
            row = [new+(i<r)-4*(low+(i<rem)) for i in range(b)]
            assert min(row)>=0 and sum(row)==count
            rows.append(row)
        low, rem = new, r
        ss = 16*ss+count
    assert b*low+rem == 8*m*comb(2**d,2)
    assert ss == 8*m*sum(2**j * (2**(d-j-1))**4 for j in range(d))
    pair_product_twice = (b-rem)*low**2 + rem*(low+1)**2 - ss
    assert pair_product_twice >= 0 and pair_product_twice % 2 == 0
    return pair_product_twice//2, rows


def finite(m,b,d,g):
    # For a slot (t,i) the cohort at depth j is (t-j) mod g. It is
    # different at every depth by translation of this exhaustive t=0 test.
    assert g>=d>=1 and len({(-j)%g for j in range(d)})==d
    # Same depth implies distinct, incomparable nodes. Thus every active
    # node is charged to a different slot. Every seed contributes <=4 roots.
    h = g*(m*capacity()+b)
    n = 8*m*g*2**d
    base = m*g*len(PLANES)*16**d
    crossings = g*balance(m,b,d)[0]
    e = base+crossings
    # Blow up n leaves equally. Union bound is sufficient.
    weight = 24*e + 6*comb(n,2) + 4*n*(n-1) + n
    assert weight == 24*e + 7*n*n - 6*n
    return n,h+1,e,F((h+1)**3*weight,n**4)


def direct(m,b,d,g):
    """Small independent recount. Build actual nodes, slots and edges."""
    from collections import defaultdict
    leaves = list(product(range(g), range(m), DIGITS, range(2**d)))
    slots = defaultdict(list)
    edges = set()
    for c,i in product(range(g),range(m)):
        for q in PLANES:
            for words in product(range(2**d),repeat=4):
                edges.add(tuple(sorted((c,i,x,y) for x,y in zip(q,words))))
    for j, row in enumerate(balance(m,b,d,True)[1]):
        for c in range(g):
            nodes = iter(product(range(m), DIGITS, range(2**j)))
            for col,amount in enumerate(row):
                for _ in range(amount):
                    i,x,p = next(nodes)
                    sides = [tuple(v for v in leaves if v[:3]==(c,i,x)
                                  and v[3]>>(d-j-1)==2*p+k) for k in range(2)]
                    slots[((c+j)%g,col)].append(sides)
            assert next(nodes,None) is None
    assert len(slots)==b*g
    for nodes in slots.values():
        used = set()
        for sides in nodes:
            for side in sides:
                assert side and not used.intersection(side)
                used.update(side)
        for u,v in choose(nodes,2):
            for q in product(*u,*v):
                edges.add(tuple(sorted(q)))
    n,a,e,_ = finite(m,b,d,g)
    assert (len(leaves),len(edges))==(n,e)
    if n<=16:
        assert all(any(q in edges for q in choose(s,4)) for s in choose(leaves,a))
    return n,e


def concrete():
    """Independent pair recount and a sharp independent set on 8960 leaves."""
    from collections import Counter
    m = 7
    g = b = d = 5
    # Recover the crossing pair counts by scanning every pair of 5-bit words.
    pairs = Counter()
    for u,v in choose(range(32),2):
        shift = (u^v).bit_length()
        pairs[d-shift,u>>shift] += 1
    assert len(pairs)==31 and sum(pairs.values())==496
    # Build each depth from the total leaf-pair load so far, in leaf pairs.
    loads, assignments = Counter(), {}
    cross = 0
    for j in range(d):
        mass = pairs[j,0]
        target, spare = divmod(8*m*sum(v for (k,_),v in pairs.items() if k<=j)//mass,b)
        for c in range(g):
            nodes = iter(product(range(m),DIGITS,range(2**j)))
            for i in range(b):
                slot = ((c+j)%g,i)
                goal = (target+(i<spare))*mass
                while loads[slot]<goal:
                    seed,root,prefix = next(nodes)
                    assignments[c,seed,root,j,prefix] = slot
                    add = pairs[j,prefix]
                    cross += loads[slot]*add
                    loads[slot] += add
                assert loads[slot]==goal
            assert next(nodes,None) is None
    assert len(assignments)==8*m*g*31
    # Plane transversals by the underlying 4-set test, independently of PLANES.
    planes = sum(a^b^c^e==0 for a,b,c,e in choose(DIGITS,4))
    assert cross+planes*32**4*m*g==889069890
    # Use one active root per slot and extend to four labels per seed.
    chosen=set()
    leaves=[]
    for c,seed in product(range(g),range(m)):
        for support in choose(DIGITS,4):
            if support in PLANES: continue
            fresh = {assignments[c,seed,r,0,0] for r in support}-chosen
            if len(fresh)==min(4,len({assignments[c,seed,r,0,0] for r in DIGITS}-chosen)):
                break
        assert support not in PLANES
        for r in support:
            leaves.append((c,seed,r,0))
            slot=assignments[c,seed,r,0,0]
            if slot not in chosen:
                leaves.append((c,seed,r,31))
                chosen.add(slot)
    assert len(leaves)==len(set(leaves))==165 and len(chosen)==25
    return len(leaves),cross


def limiting(t):
    # Limiting coefficient per seed from the two geometric sums.
    p = F(1,2)/(1-F(2,4))
    squares = F(1,4)/(1-F(2,16))
    c = (24*len(PLANES) - 3*8*squares)/8**4
    assert p==1 and squares==F(2,7) and c==F(9,112)
    return (4+t)**3*(c+3*p*p/(64*t))


def main():
    print("Small explicit leaf graphs", direct(1,1,1,1), direct(1,1,2,2),
          direct(2,2,2,2))
    n,a,e,f = finite(7,5,5,5)
    assert (n,a,e)==(8960,166,889069890) and f < F(15543,1000)
    print("Small witness", n,a,e,f,trunc(f))
    print("Concrete independent set size and crossing count", concrete())
    n,a,e,f = finite(M,B,D,G)
    limit = limiting(F(B,M))
    assert limit == F(432746653540414065961,28294034687878806000)
    assert limit < f < F('15.29462511494704515') < 16 < REFERENCE < SID
    print("Finite n, expanded capacity, leaf edges", n,a,e)
    print("Finite c4 <=", f, "truncated", trunc(f))
    print("Limit c4 <=", limit, "truncated", trunc(limit))
    print("Saving vs reference >", trunc(REFERENCE-limit))
    return limit


if __name__ == '__main__':
    main()
