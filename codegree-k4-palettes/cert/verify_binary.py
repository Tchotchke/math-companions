"""Exact binary mask, star, tournament, stability and example checks for Section 4."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product

if not __debug__:
    raise RuntimeError("Checks require assertions")

GRID = tuple(map(Q, range(4)))  # Interpolate identities of degree <= 3 per variable.
L = Q(5, 3)
BITS = (0, 1)
SIZE = [bin(i).count('1') for i in range(256)]
MASKS = range(16)
HALF = Q(1, 2)


def arc(mask, a, b):
    return (mask >> (2*a + b)) & 1


def compatible(r, s):
    return not any(arc(r, a, b)*arc(r, c, d)*arc(s, a, c)*arc(s, b, d)
                   for a, b, c, d in product(BITS, repeat=4))


PAIRS = [(r, s) for r, s in product(MASKS, repeat=2) if compatible(r, s)]


def triangle(a, b, c):
    return any(arc(a, x, y)*arc(b, x, z)*arc(c, y, z)
               for x, y, z in product(BITS, repeat=3))


def binary():
    # With a nonempty opposite mask, only the two stars have size above two.
    allowed = [a for a in MASKS if any(b and compatible(a,b) for b in MASKS)]
    assert allowed == [a for a in MASKS if a & 9 != 9]
    stars = [a for a in allowed if SIZE[a] > 2]
    assert stars == [7,14] and len(allowed) == 12
    for H in stars:
        for a,b in product(allowed, repeat=2):
            k = sum(not triangle(*t) for t in permutations((H,a,b)))
            if SIZE[a] == SIZE[b] == 2:
                assert k <= 2
            if min(SIZE[a],SIZE[b]) >= 2 and max(SIZE[a],SIZE[b]) == 3:
                assert k == 0
            if (a == H and b) or (b == H and a):
                assert k == 0
    assert all(triangle(*t) for t in product(stars, repeat=3))
    for a,b in PAIRS:
        assert not (a & b & 9) and not (a & b & 6 == 6)
        if a in stars:
            assert SIZE[b] <= 1 + SIZE[b & 9] <= 2
        if SIZE[a] == SIZE[b] == 2:
            assert {a,b} <= {3,5,6,10,12} and (a,b) != (6,6)
    for loop in (1, 8):
        masks = [a for a in MASKS if not a & loop]
        for t in product(masks, repeat=3):
            if sum(SIZE[a] for a in t) > 6:
                assert triangle(*t)
    assert all(compatible(m, 2) for m in (3, 12, 7))
    assert not triangle(3, 12, 7) and SIZE[3]+SIZE[12]+SIZE[7] == 7
    assert not triangle(15, 15, 0) and compatible(15,0)
    # A maximizing cell can make a pair unmarked despite positive mean sum.
    assert all(compatible(a,10) and compatible(b,0) for a,b in ((7,0),(3,15)))
    assert SIZE[3]+SIZE[15] > SIZE[7]+SIZE[0]
    assert SIZE[3]+SIZE[10] == 4 and Q(SIZE[7]+SIZE[3],2)+SIZE[10]-4 == HALF
    for T,z,g,h in product(GRID, repeat=4):
        f,p = (1+T+z-g)/2, (1-T-z-g)/2
        assert f+p+g == 1 and f-p-z == T and 1-T-3*z == 2*(p-z)+g
        # h is the mass of the chosen star. The gap increases when h is replaced by f/2.
        raw = 2*g*g+4*(1-(1-p)**2)-8*h*(p-z)
        upper = 2*g*g+8*p-4*p*p-4*f*(p-z)
        assert upper-raw == 4*(2*h-f)*(p-z)
        low = 3-L*(HALF+T)
        assert low == Q(13,6)-5*T/3 == 6*(HALF-L*T/4)-L*(1-T)/2

        def gap(a,b):
            return 2-2*T+2*T*b+2*b*b-(2*T+4*b)*a-low

        assert upper-low == gap(g,z)
        U,G = (1-T)/3, Q(1,18)-T/9
        assert gap(0,U) == (2*T+1)*(1-4*T)/18
        assert gap(0,Q(1,4)) == (4*T-1)/24
        assert gap(g,z)-gap(G,z) == (G-g)*(2*T+4*z)
        assert gap(G,U)-gap(G,z) == 2*(U-z)*(T+U+z-2*G)
        assert gap(G,U) == -(20*T*T+1)/54
        floor = (Q(7,36)+10*T/9)/2
        assert f-HALF-floor == (z-Q(1,4)+G-g)/2
        assert 2*floor**2-L*T/4 == ((40*T-Q(13,2))**2+Q(27,4))/2592
    print("PASS two stars, 12^2 companion pairs each, star deficit algebra and loop tests")


def subsets(xs):
    for size in range(len(xs)+1):
        yield from combinations(xs, size)


order=('ab','ac','bc','bd','cd','da')


def tournaments():
    # A tournament is strong iff it has no nonempty proper sink subset.
    for n,representative,expected in [(2,(),0),(3,('ab','bc','ca'),2),(4,order,24)]:
        V="abcd"[:n]
        canon={frozenset((p[V.index(u)],p[V.index(v)]) for u,v in representative)
               for p in permutations(V)} if representative else set()
        strong=set()
        for bits in product(range(2),repeat=n*(n-1)//2):
            arcs=frozenset((i,j) if b else (j,i) for (i,j),b in zip(combinations(V,2),bits))
            if any(0<len(S)<n and all(i not in S or j in S for i,j in arcs)
                   for S in subsets(V)): continue
            strong.add(arcs)
        assert strong==canon and len(strong)==expected
    for flags in product(range(2),repeat=3):
        # At i divide by outgoing excess. Charge L*w_i when light.
        # A heavy arc i->j charges w_i/(2*excess_j) >= w_i at j.
        charges=[Q(0)]*3
        for i in range(3):
            if not flags[i]: charges[i]+=L
            if flags[i-1]: charges[i-1]+=1
        assert min(charges)>=1
    print("PASS tournaments on 2 to 4 parts, all 8 cyclic heavy/light patterns")


def rows_for(H,v):
    # Positive vector w=(A,B,C,D). Each option is a row with row.w > 0.
    # If O>I, use 3(O-I). Otherwise use 3P-5w_v+6(O-I).
    def entries(u):
        if u==v: return (0,-5)
        if v+u in H:
            return (3,6) if H[v+u] else (0,3)
        return (-3,-6) if H[u+v] else (0,0)
    rows=list(zip(*(entries(u) for u in 'abcd')))
    return [r for r in rows if max(r)>0 and
            (r==rows[0] or any(v+u in H and not H[v+u] for u in 'abcd'))]


# Multipliers on a,b,c,d rows. Independently verify every use below.
witnesses = (
    (0,0,1,1),(1,0,1,1),(1,0,1,0),(0,1,0,1),(1,0,0,1),(1,0,1,2),
    (1,1,0,1),(1,0,2,1),(1,0,2,0),(0,1,1,2),(1,1,0,2),(0,1,1,1),
    (2,2,3,3),(3,2,0,5),(3,2,3,8),(1,2,0,3),(3,1,1,2),(1,1,1,2),
    (2,1,2,3),(0,1,0,2),(2,1,0,1),(0,1,2,2),(0,3,2,3)
)


def contradiction(rows, weights):
    assert len(rows)==len(weights)==4 and min(weights)>=0 and max(weights)>0
    return all(sum(v*w for v,w in zip(column,weights))<=0 for column in zip(*rows))


def final_case(H,rows):
    # Normalize D=1. c has no heavy out, so cd is positive.
    # If bd had no positive excess then B<C/L and B+C<1, impossible at a.
    assert rows[1:]==((-6*H['ab'],-5,3,3),(-6*H['ac'],0,-5,3),(3,0,0,0))
    assert (1+1/L)/L==Q(24,25)<1
    # x = sqrt(2 D_d), k <= (1+x)/2. Reverse mixed deficit at b,d and c,d.

    for x in GRID:
        assert HALF-(1+(1+x)/2)/4 == (1-x)/8
        assert x*x+(1-x)/4 == (x-Q(1,8))**2+Q(15,64)
    amin=Q(15,64)
    ab,ac=H['ab'],H['ac']
    cmax=(1-2*ac*amin)/L
    bmax=(1+cmax-2*ab*amin)/L
    # This violates the necessary I<O+P/2 at a, independent of its split.
    assert (1+ab)*bmax+(1+ac)*cmax <= Q(783,400) < 2


def branches():
    for I,O,P,w,u in product(GRID[:3], repeat=5):
        slack=(O-I)/2+u*(P-L*w)
        assert (O-I)/2+P/4-slack == (Q(1,4)-u)*P+u*L*w
        assert u*(P-L*w-2*(I-O))-slack == (HALF-2*u)*(I-O)
    counts=Counter()
    for bits in product(BITS, repeat=6):
        H=dict(zip(order,bits))
        last=H['da'] and not any(H[e] for e in ('bc','bd','cd'))
        opts=[rows_for(H,v) for v in 'abcd']
        for v,rs in zip('abcd',opts):
            assert len(rs)==len({H[e] for e in H if e.startswith(v)})
        for rows in product(*opts):
            if last:
                final_case(H,rows)
                counts["reverse deficit"] += 1
            else:
                assert any(contradiction(rows,w) for w in witnesses), (H,rows)
                counts["row sums"] += 1
    assert counts == {"row sums":138, "reverse deficit":6}
    print("PASS 64 heavy/light patterns, 144 branches",dict(counts))


def stability():
    # Maximum number of internally permissible permutations with a
    # distinguished size-3 or size-4 relation, by companion sizes.
    for a,b,c in product(MASKS, repeat=3):
        if SIZE[a] < 3:
            continue
        k = min(4, sum(not triangle(*t) for t in permutations((a,b,c))))
        i,j = sorted((SIZE[b],SIZE[c]))
        if i == 0:
            continue
        if SIZE[a] == 4:
            assert k <= {(1,1):4,(1,2):3,(2,2):2}.get((i,j),0)
        elif j <= 3:
            assert k <= {(1,1):4,(1,2):4,(1,3):3,(2,2):3}.get((i,j),0)
            if i == j == 2 and a in (7,14):
                assert k <= 2

    def K(x,z,p):
        f = x+p+2*z
        g = 1-z-p-f
        return 4*(2*z-z*z)+4*p*p+8*p*g+6*p*f+3*g*g

    def L(x,z):
        return 4*(2*z-z*z)+2*(1-2*z-x/2)**2

    for x,z,p in product(GRID, repeat=3):
        assert L(x,z) == L(x,0)+4*z*z+4*x*z
        assert L(x,0)==2-2*x+x*x/2
        assert L(x,(1-x/2)/2)==3-x-x*x/4
        v=1-2*z-x/2-p/2
        assert 2*v*(v+p)==2*(1-2*z-x/2)**2-p*p/2
        assert K(x,z,p) == K(x,z,0)+6*p*p+(10*x+24*z-4)*p
        assert K(x,z,0)==3*(1-x)**2+23*z*z+(18*x-10)*z
        assert K(x,z,(1-3*z-x)/2)==Q(5,2)-x*x/2-2*x+z*z/2-z
        assert 3-x-K(x,(1-x)/3,Q(0)) == (4*x*x+7*x+7)/9
        assert 3-x-3*(1-x)**2 == x*(5-3*x)
        # For a star the cap is K-g^2. Both endpoint tests remain convex.
        star = K(x,z,p)-(1-x-2*p-3*z)**2
        assert star == 2*(1-x)**2+14*z*z+(12*x-4)*z+2*p*p+(6*x+12*z)*p
        assert 4*(2*Q(1,3)-Q(1,3)**2) < Q(5,2)
        assert 4*(x/24)*(x-12*x/24)==x*x/12
        assert 3-2*z*(x+2*p)==6*(HALF-z*p)-2*z*(x-p)
    assert Q(5,2)+Q(8,50)<Q(27,10)
    alpha = Q(1,32)
    assert 4*(3*alpha/Q(20)-3*alpha**2/2) > Q(1,100)
    eps = Q(1,10**7)
    assert 12*eps < Q(1,900)**2
    assert eps+16*Q(1,900) < Q(1,50)
    assert eps/8 < (Q(51,100)-HALF)**2
    assert eps+17*100*eps < 1 and Q(17,50) < 1
    assert 2+Q(1,3)-Q(7,8)+4*eps < 2
    assert 4*eps < 2
    print("PASS one-sided stability, score-zero reduction and perturbation constants")


def endpoints():
    for x in GRID:
        assert 1-(7+x+x*x)/9 == (1-x)*(2+x)/9
        assert x-(2*x-1)**2 == (1-x)*(4*x-1)
        assert 2*(x-1)-2*(2*x-1)**2 == -Q(7,8)-8*(x-Q(5,8))**2
    assert 2-Q(5,3) == Q(1,3) < Q(7,8)
    print("PASS endpoint costs")


def weighted():
    b = Q(1,1024)
    d = 2-4*Q(1,128)
    assert (d+HALF)/4-4*b > HALF
    assert b/3 == Q(1,3072)
    # Endpoints of the concave collision bound.
    for s in (Q(1,8),Q(1,4)):
        assert (2*d-Q(3,2))*s-Q(1,4)-Q(9,4)*(s*s+(s-Q(1,8))/2) >= 20*b
    for x,y in product(GRID, repeat=2):
        assert x*x-(1+3*y)*x == (x-(1+3*y)/2)**2-(1+3*y)**2/4
        # Biased case, completing the square in the orientation bias x,
        # using y for the collision probability and z for a part mass.
        for z in GRID:
            assert -3*x*x+3*(z-y)*x == 3*(z-y)**2/4-3*(x-(z-y)/2)**2
        assert Q(1,4)+3*y/2-5*y**2/4-HALF == (1-y)*(5*y-1)/4
        assert y*(1-y) == Q(1,4)-(y-HALF)**2
        assert 1-(1-y)**2 == y+y*(1-y)
    # The endpoint with no simultaneous off-diagonal arcs has density <= p.
    for p in GRID:
        assert p*p+p*(1-p)==p
        assert p+(1-p*p)==1+p*(1-p)
    assert Q(51,100)*Q(1,5)+Q(49,100)*2*Q(4,5)*Q(1,5) == Q(647,2500) > Q(1,5)
    print("PASS unequal-weight margin, biased orientation inequalities")


def rule(parts, colors, kind):
    i,j,k = parts
    a,b,c = colors
    if i < 0:
        return a != b
    if i == k:
        return False
    if kind == 'turan':
        if i == j or j == k:
            return (k-i) % 3 == (1 if i == j else 2)
        return True
    if i == j or j == k:
        x,y = (b,c) if i == j else (a,b)
        star = ((k-i) % 7 <= 3) == (i == j)
        return not (x and y) if star else y == 1
    # Cross bit 0 belongs to the star endpoint, bit 1 to the strip.
    ends = [v if ((w-v)%7 <= 3) == (t==0) else w
            for v,w,t in ((i,j,a),(i,k,b),(j,k,c))]
    return len(set(ends)) == 3


def witness(kind, weights):
    assert sum(weights.values()) == 1
    V = sorted(weights)
    pairs = list(combinations(range(4),2))
    faces = list(combinations(range(4),3))
    need = [tuple(pairs.index(e) for e in combinations(f,2)) for f in faces]
    cubes = {u: {z for z in product(BITS,repeat=3) if rule(u,z,kind)}
             for u in combinations_with_replacement(V,3)}
    for parts in combinations_with_replacement(V,4):
        rules = [cubes[tuple(parts[i] for i in f)] for f in faces]
        for word in product(BITS, repeat=6):
            assert not all(tuple(word[j] for j in s) in r for s,r in zip(need,rules))
    D = {(i,j):sum(m*len(cubes[tuple(sorted((i,j,k)))])/8 for k,m in weights.items())
         for i,j in product(V,repeat=2)}
    A = sum(weights[i]*D[i,i] for i in V)
    G = sum(weights[i]*weights[j]*D[i,j] for i,j in D)
    W = sum(weights[i]*weights[j] for i,j in D if i!=j)
    X = sum(weights[i]*weights[j]*D[i,j] for i,j in D if i!=j)/W
    print("PASS",kind,len(V),"parts, diagonal",A,"off-diagonal",X,"global",G)
    return A,X,G,D


def examples():
    A,X,G,_ = witness('turan',{i: Q(1,3) for i in range(3)})
    assert (A,X,G)==(Q(1,3),Q(2,3),Q(5,9))
    A,X,G,_ = witness('rodl',{-2:HALF,-1:HALF})
    assert A==X==G==HALF
    A,X,G,D = witness('star',{i: Q(1,7) for i in range(7)})
    assert all(d == (Q(15,28) if i==j else Q(5,14)) for (i,j),d in D.items())
    rates = {(1-Q(bit,2)+(HALF,bit)[pos]+Q(5,4))/7 for bit,pos in product(BITS,repeat=2)}
    assert rates == {Q(9,28),Q(11,28)}
    for bit in BITS:
        tail = sum(Q(arc(7,bit,b),2) for b in BITS)
        first = sum(Q(arc(10,bit,b),2) for b in BITS)
        last = sum(Q(arc(10,b,bit),2) for b in BITS)
        assert (tail, first, last) == (1-Q(bit,2), HALF, bit)
        for z in (0,1):  # affine in the proportion preceding the head
            rate = (tail+(1-z)*first+z*last+Q(5,4))/7
            assert rate == (Q(11-2*z,28),Q(9+2*z,28))[bit]
    assert G == Q(75,196) and G-HALF == -Q(23,196)
    e = Q(1,10)
    A,X,G,D = witness('prefix',{-2:(1-e)/2,-1:(1-e)/2,**{i:e/7 for i in range(7)}})
    assert all(D[i,i] == (HALF if i < 0 else HALF+e/28) for i in range(-2,7))
    assert A-HALF == e**2/28 and G-HALF == -23*e**3/196
    assert (X-HALF)*(1-(1-e)**2/2-e**2/7) == -6*e**3/49
    assert (A+X)/2 == Q(775717,1551200) > HALF
    assert (A+G)/2 == Q(196047,392000) > HALF
    for e in GRID:
        assert -23*e**3/196 - e**3/196 == -6*e**3/49
    print("PASS prefix counterexample, half blends", (A+X)/2,(A+G)/2)


if __name__ == "__main__":
    binary()
    tournaments()
    branches()
    stability()
    endpoints()
    weighted()
    examples()
