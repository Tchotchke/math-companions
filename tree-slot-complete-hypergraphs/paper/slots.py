#!/usr/bin/env python3
"""Binary slots, the five-uniform comb, and finite tree witnesses for k=9,...,25."""
from fractions import Fraction as F
from itertools import combinations as C, product
from math import comb, prod

if not __debug__:
    raise RuntimeError("assertions required")

def digits(x, d=12):
    # Display ceilings so every printed decimal upper bound is safe.
    z, r = divmod(-(-x.numerator*10**d//x.denominator), 10**d)
    return f"{z}.{r:0{d}d}"

# Complements of the archived blocks, zero-based hexadecimal labels.
H5 = """
69abc 5789a 5678c 478bc 4678a 45abc 456ac 4569b 389bc 367ac 3679b 357ab 3568a 3489b
3479c 3468c 3458a 34567 279bc 268ac 2689b 258ab 2567a 2489c 2479b 2467c 2457a 24568
2378a 23678 2359a 23578 2356c 234bc 2346a 17abc 16789 158bc 156ab 1569c 148ab 1478c
146bc 1469a 145ac 1457b 1389a 1368b 135bc 13589 1357a 134ab 12abc 1279a 1267b 1258a
12579 1245b 12378 12369 1234c 079ac 0678b 0589c 0578a 056bc 0569a 0489a 046ab 0469c
04579 038ab 03689 0359c 0358b 0349a 0347c 029ac 027ab 02679 0257b 0248c 02459 02378
0236b 0235a 019bc 019ab 0189b 016ac 0169b 01456 0139b 0138c 01367 01348 0127c 01268
01247
"""
H6 = """
5789ab 46789a 45689b 4567ab 3679ab 35689a 35678b 34789b 3468ab 3459ab 34578a 345679
2678ab 2569ab 256789 2489ab 24679b 24579a 24578b 24568a 23789a 23689b 2358ab 23579b
23567a 2347ab 23469a 234678 234589 23456b 1689ab 15679b 15678a 1479ab 14678b 1458ab
145789 14569a 1378ab 136789 13589b 13579a 1356ab 13489a 13469b 13467a 13457b 134568
12789b 12679a 12589a 1257ab 12568b 12478a 1246ab 124689 12459b 124567 1239ab 12368a
12367b 123578 123569 12348b 123479 12345a 06789b 0568ab 05679a 0478ab 0469ab 04589a
04579b 045678 0389ab 03678a 0357ab 035789 03569b 03479a 034689 03467b 03458b 03456a
0279ab 02689a 02589b 02578a 02567b 024789 02468b 02467a 0245ab 024569 02378b 0236ab
023679 02359a 023568 02349b 02348a 023457 01789a 0167ab 0159ab 01578b 015689 01489b
01468a 014679 01457a 01456b 01379b 01369a 01368b 01358a 013567 0134ab 013478 013459
0128ab 01269b 012678 012579 01256a 01249a 01247b 012458 012389 01237a 01235b 012346
"""

def decode(blocks):
    return {tuple(int(c,16) for c in w) for w in blocks.split()}

def covers(n,a,r,E):
    assert all(len(q)==r and tuple(sorted(set(q)))==q and 0<=min(q)<=max(q)<n for q in E)
    assert all(any(q in E for q in C(S,r)) for S in C(range(n),a+1))

def tree():
    for left,right in product(range(2), repeat=2):
        assert left+right==(left|right)+left*right
    for q in (2,3):
        for state in product(range(2),repeat=2*q):
            active=[state[2*i]*state[2*i+1] for i in range(q)]
            if sum(active)==q:
                assert prod(state)==1
                if q==3:
                    for marker in range(6):
                        assert prod(state[:marker]+state[marker+1:])==1
    # Priority marker: two smallest lower endpoints, ignoring tied endpoints.
    for x in product(range(5), repeat=3):
        a,b,c=sorted(x)
        assert a*b==min(i*j for i,j in C(x,2))
    # Newton identity on coefficients of three monomial shapes.
    for n in (1,2,3,4):
        for v in product(range(4),repeat=n):
            z=sum(v)
            assert 6*sum(map(prod,C(v,3)))==z**3-3*z*sum(i*i for i in v)+2*sum(i**3 for i in v)

def comb_integral(roots):
    # Condition on the largest position z. Between consecutive endpoints,
    # H(z) = h and twice the integral of y H(y) from 0 to z is b + h z^2.
    cuts = sorted({F(0)} | {u for u, weight in roots})
    value = F(0)
    for lo, hi in zip(cuts, cuts[1:]):
        h = sum(weight for u, weight in roots if u >= hi)
        b = sum(weight*u*u for u, weight in roots if u <= lo)
        value += F(3, 4)*h*(b*b*(hi-lo) + 2*b*h*(hi**3-lo**3)/3
                            + h*h*(hi**5-lo**5)/5)
    return value

def box_integral(roots):
    # Independently expand over ordered boxes. Integrating xyz/max(x,y,z)
    # gives (1/8) times the integral of prod min(z,side)^2 / z^2 on (0,∞).
    value = F(0)
    for triple in product(roots, repeat=3):
        a, b, c = sorted(u for u, weight in triple)
        box = a**5/5 + a*a*(b**3-a**3)/3 + a*a*b*b*(c-b) + a*a*b*b*c
        value += prod(weight for u, weight in triple)*box/8
    return value

def comb_cost(E, m, t, x):
    L, D = 10**9, 256
    M = L**2
    assert len(x) == 13 and 0 < min(x) <= max(x) <= 1
    assert all(z.denominator == 1 for z in [m*M, t*M] + [u*L for u in x])
    assert m > 0 and t*M > L+D
    A = 1 + m*sum(x)
    P = (1 + m*sum(u*u for u in x))/2
    roots = [(F(1), F(1))] + [(u, m) for u in x]
    integral = comb_integral(roots)
    assert integral == box_integral(roots)
    seed = m*sum(prod(x[i] for i in e) for e in E)
    h = 1 + 6*m + 2*t
    factor = 120*h**4/A**5
    limit = factor*(seed + integral/(6*t*t))
    # M singleton roots, m*M seeds and t*M slots. Reserve L+D slots
    # for ancestors and charge all repetitions at terminal leaves.
    tail = A/(2*L)
    error = A*P*tail + D*A*tail**2/2
    finite = factor*(seed + (integral/6 + error)/(t-F(L+D, M))**2)
    finite += (h*M)**4 * F(comb(5, 2), L*2**D*M)/A
    return integral, limit, finite

def five():
    E = decode(H5)
    covers(13, 6, 5, E)
    assert len(E) == 99
    _, old, uniform = comb_cost(E, F(692, 1000), F(115, 100), [F(237, 1000)]*13)
    assert old == F(30280052094250886605392716722411044, 183960626470852259816966678933125)
    assert old < uniform < F('164.600726461') < 5**4*F(5, 16) == F(3125, 16)
    weights = (222, 205, 241, 224, 246, 257, 204, 241, 224, 271, 210, 246, 284)
    integral, limit, finite = comb_cost(E, F(714, 1000), F(1178, 1000),
                                        [F(u, 1000) for u in weights])
    assert integral == F(107388549663943150601703, 156250000000000000000000)
    assert limit < F('164.239612')
    assert limit < finite < F('164.239615') < old
    print('c5 integral (both methods)', integral, 'uniform finite upper', digits(uniform))
    print('c5 limit', limit, digits(limit, 18), 'finite upper', digits(finite, 18))
    return finite

def slot_class(M, D, slots, depths):
    # At every refinement, a pair unit becomes four units. Only active
    # depths may add nodes. Earliest slots receive the ceilings.
    p1 = [0]*slots
    p2 = [0]*slots
    p3 = 0
    for j in range(D):
        count = 12*M*2**j if j in depths else 0
        if count:
            low, rem = divmod(4*sum(p1) + count, slots)
            new = [low + (i < rem) for i in range(slots)]
        else:
            new = [4*u for u in p1]
        added = [v-4*u for u, v in zip(p1, new)]
        assert min(added) >= 0 and sum(added) == count
        p1 = new
        p2 = [16*u+k for u, k in zip(p2, added)]
        p3 = 64*p3 + count
    # Check all three totals directly in final pair units. The mixed
    # term needs per-slot second moments even within a single class.
    for r, total in enumerate((sum(p1), sum(p2), p3), 1):
        assert total == sum(12*M*2**j*4**(r*(D-j-1)) for j in depths)
    sixfold = sum(u**3 - 3*u*v for u, v in zip(p1, p2)) + 2*p3
    assert sixfold > 0 and sixfold % 6 == 0
    return sum(p1), sixfold//6

def six():
    E = decode(H6)
    covers(12, 6, 6, E)
    assert len(E) == 132
    assert len({p for e in E for p in C(e, 5)}) == comb(12, 5) == 6*len(E)
    M, D, B = 13000, 128, 7917
    assert B == 4000 + 3917 and 12*M == 39*4000
    assert len({(-j) % D for j in range(D)}) == D
    depths_b = set(range(1, 7))
    loads_a, triples_a = slot_class(M, D, 4000, set(range(D)) - depths_b)
    loads_b, triples_b = slot_class(M, D, 3917, depths_b)
    assert loads_a + loads_b == 12*M*comb(2**D, 2)
    N, h = 12*M*D*2**D, (6*M+2*B)*D
    edges = D*(M*len(E)*64**D + triples_a + triples_b)
    finite = h**5*(F(720*edges, N**6) + F(15, N))
    assert finite < F('1062.475139') < 6**5*F(17, 64) == F(4131, 2)
    print('c6 depth split', 4000, 3917, 'finite upper', digits(finite, 18))
    return finite

PLANES={q for q in C(range(8),4) if q[0]^q[1]^q[2]^q[3]==0}

def bounded_mass():
    # Divide by W > 0. The worst allowed squared mass of each affine
    # root is 1/2 in these units. Free singleton directions add at most 1
    # each, and rank is additive across the direct summands.
    for mask in range(256):
        subset = [v for v in range(8) if mask & (1 << v)]
        span = {0}
        for v in subset:
            # Homogeneous coordinates (1,v) over F_2.
            span |= {z ^ (8 | v) for z in span}
        rank = len(span).bit_length() - 1
        assert len(span) == 2**rank and F(len(subset), 2) <= rank
        if len(subset) == 4:
            assert (rank == 3) == (tuple(subset) in PLANES)

def two_target():
    w = (17, 17, 17, 16, 15, 15, 12, 12)
    base = 24*sum(prod(w[i] for i in q) for q in PLANES)
    base += 6*sum(x*x*y*y for x, y in C(w, 2))
    assert base == 26339988 and sum(w) == 121
    price = base
    masses = []
    for i, x in enumerate(w):
        # Order first by mass, then lexicographically. Avoiding either
        # target leaves a plane, avoiding both leaves just two roots.
        (a, p), (b, q) = sorted((sum(w[v] for v in t), t)
                                 for t in PLANES if i not in t)[:2]
        assert all(tuple(sorted(set(range(8))-set(t))) in PLANES for t in (p, q))
        assert len(set(p) & set(q)) == 2
        masses.append((a, b))
        price += F(5, 16)*x**4 + 4*x**3*(a + F(5, 16)*(b-a))
    assert masses == [(54, 57)]*2 + [(54, 58)]*2 + [(57, 58)]*2 + [(60, 60)]*2
    cost = price/sum(w)**4
    assert cost == F(528167993, 3429742096) < F('0.154')
    print('Two-target six-vertex cost', cost)
    return cost

def critical():
    covers(8,4,4,PLANES)
    assert len(PLANES)==14
    for i in range(8):
        # Two coordinate planes missing i. The complement of either is
        # a plane; the complement of the union is a line.
        targets=[{v for v in range(8) if (v^i)&b} for b in (1,2)]
        for j in (0,1):
            assert len(targets[j])==4 and i not in targets[j]
            assert tuple(sorted(set(range(8))-targets[j])) in PLANES
        assert len(set(range(8))-targets[0]-targets[1])==2
    # Exhaust internal Giraud triples, quartets and five-sets by first
    # half size. The costlier triple color is AAA or an equal-row ABB.
    for n in (3,4,5):
        count=0
        for i in range(n+1):
            cells=list(product(range(i),range(i,n)))
            hits=0
            for bits in product(range(2),repeat=len(cells)):
                def edge(q):
                    a=sum(v<i for v in q)
                    if a!=2: return a in (0,4)
                    return sum(z for (x,y),z in zip(cells,bits) if x in q and y in q)%2==0
                def designated(t):
                    a=sum(v<i for v in t)
                    if a!=1: return a==3
                    return sum(z for (x,y),z in zip(cells,bits) if x in t and y in t)%2==0
                if n==3:
                    hits+=designated(range(n))
                    continue
                if any(map(edge,C(range(n),4))):
                    hits+=1
                else:
                    assert n==4 and {sum(v<i for v in t)%2 for t in C(range(n),3)}=={0,1}
                    assert {designated(t) for t in C(range(n),3)}=={False,True}
            count+=comb(n,i)*F(hits,2**len(cells))
        assert count/2**n==(F(5,16) if n in (3,4) else 1)

TABLE={8:765046,10:729885,14:725684,17:722438,20:715601,23:714739}
# m affine seeds, p isolated roots of weight w. b=k-1-4m-p slots.
DATA=[(1,2,2415),(1,2,3125),(2,0,0),(2,1,2167),(2,2,2091),
      (2,2,2695),(3,0,0),(3,0,0),(3,1,2602),(3,2,2353),(3,2,2818),
      (4,0,0),(4,1,2195),(4,1,2799),(4,2,2477),(5,0,0),(5,0,0)]

def finite4(k,m,p,w):
    b=k-1-4*m-p
    d=b-1
    assert 1<=d<=4 and 0<=p<=2
    weights=[F(1)]*(8*m)+[w]*p
    loads=[F(0)]*b
    base=24*14*m
    cross=internal=links=0
    for r,x in enumerate(weights):
        affine=r<8*m
        # A root uses every slot once, in this order. First d are
        # proper levels, the last one the terminal pair slot.
        order=sorted(range(d),key=loads.__getitem__)+[d]
        if k==10:
            assert (m,p,b)==(1,2,3)
            order=[2,1,0] if affine else [r%2,1-r%2,2]
        assert sorted(order)==list(range(b))
        for j,slot in enumerate(order):
            # UNordered pair mass per node, including terminal repeats.
            z=x*x/(4**j*(2 if j==d else 4))
            for _ in range(2**j):
                cross+=24*z*loads[slot]
                loads[slot]+=z
        # For k=10 terminal slot 0 exclusively uses affine targets and
        # terminal slot 2 exclusively uses singletons. Otherwise there is
        # only one terminal slot. Resolve the targets after seeing its source.
        avail=p-int(not affine)
        if k==10 and affine: avail=0
        use_giraud=avail!=1
        f=F(5,16) if use_giraud else F(1)
        target=w if avail else F(4)
        internal+=f*x**4/8**d
        links+=4*target*x**3/4**d
    assert sum(loads)==sum(x*x for x in weights)/2
    cost=(base+cross+internal+links)/sum(weights)**4
    return cost, cost*(k-1)**3/24

def finite_rows():
    critical()
    rows = {}
    for k,(m,p,z) in enumerate(DATA,9):
        cost,v=finite4(k,m,p,F(z,1000))
        j=max(i for i in TABLE if i<=k)
        print(k,m,p,z,k-1-4*m-p,'t',cost,'rescaled',digits(v),'vs',j,TABLE[j])
        assert v<F(TABLE[j]-1,10**6)
        rows[k] = cost
    assert set(rows) == set(range(9, 26))
    return rows

AFFINE_REFERENCE=F(432746653540414065961,28294034687878806000)
AFFINE_CEILING=F("15.29462511494704514995")
def phi(t):
    return (4+t)**3*(F(9,112)+F(3,64)/t)

def four():
    # Limit optimization, followed by a separate finite equal-leaf witness.
    m,b,d=10**14,70865378927827,256
    v=phi(F(b,m))
    assert AFFINE_REFERENCE==phi(F(59984,84645))
    assert v<AFFINE_CEILING<AFFINE_REFERENCE
    assert F(57,10**21)<AFFINE_REFERENCE-v<F(58,10**21)
    assert len({(-j)%d for j in range(d)})==d
    rem=low=squares=0
    for j in range(d):
        count=8*m*2**j
        x,r=divmod(4*(b*low+rem)+count,b)
        assert x>=4*(low+int(rem>0))
        assert (x-4*low)*b+r-4*rem==count
        low,rem=x,r
        squares=16*squares+count
    assert b*low+rem==8*m*comb(2**d,2)
    twice=(b-rem)*low**2+rem*(low+1)**2-squares
    assert twice>0 and twice%2==0
    N,h=8*m*d*2**d,(4*m+b)*d
    e=d*(m*len(PLANES)*16**d+twice//2)
    finite=h**3*(F(24*e,N**4)+F(6,N))
    assert v<finite<AFFINE_CEILING
    print('c4 limit',v,'finite upper',digits(finite,26),'saving',digits(AFFINE_REFERENCE-v,26))
    return finite

def main():
    tree()
    bounded_mass()
    return (four(), five(), six()), finite_rows(), two_target()


if __name__ == '__main__':
    main()
