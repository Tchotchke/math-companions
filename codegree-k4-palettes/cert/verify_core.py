"""Mixed frontier, permutation caps, fractional covers and kernel tests."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod

if not __debug__:
    raise RuntimeError("Assertions are required")

half = Q(1, 2)


class Poly:
    """Expanded polynomial over Q. Keys are sorted tuples of indeterminates."""
    def __init__(self, value):
        if isinstance(value, dict):
            self.terms = {k: v for k, v in value.items() if v}
        elif isinstance(value, str):
            self.terms = {(value,): Q(1)}
        else:
            assert isinstance(value, (int, Q))
            self.terms = {(): Q(value)} if value else {}

    def __add__(self, other):
        a = self.terms.copy()
        for k, c in poly(other).terms.items():
            a[k] = a.get(k, 0) + c
        return Poly(a)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -c for k, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        a = {}
        for k, c in self.terms.items():
            for l, d in poly(other).terms.items():
                key = tuple(sorted(k + l))
                a[key] = a.get(key, 0) + c*d
        return Poly(a)

    __rmul__ = __mul__

    def __truediv__(self, n):
        return self * Q(1, n)

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        return prod([self]*n, start=Poly(1))

    def at(self, **values):
        return sum((c*prod(values.get(i, Poly(i)) for i in k)
                    for k, c in self.terms.items()), Poly(0))


def poly(x):
    return x if isinstance(x, Poly) else Poly(x)


def variables(names):
    return tuple(map(Poly, names.split()))


def equal(a, b):
    diff = (poly(a)-b).terms
    assert not diff, diff


def pairs(n):
    return set(product(range(n), repeat=2))


def compatible(R, S):
    return all((x, z) not in S or (y, w) not in S for (x, y), (z, w) in product(R, repeat=2))


def triangles(n, F, G, L):
    return {(x, y, z) for x, y, z in product(range(n), repeat=3)
            if (x, y) in F and (x, z) in G and (y, z) in L}


def subsets(xs):
    items = sorted(xs)
    for size in range(len(items)+1):
        for part in combinations(items, size):
            yield set(part)


def identities():
    a, r, s, h, t, m, n, p, q, u, v = variables("a r s h t m n p q u v")
    b = 1-a
    equal(r+s*s-s-r*r, (r-s)*(1-r-s))
    equal(r+s-1-s*(1-s), r+s*s-1)
    equal(a*b-s*(1-s), (a-s)*(b-s))
    equal(a*b, Q(1,4)-(a-half)**2)
    equal((s*(1-s))**2, (1-s)**2*s**2)
    # Case I after restricting the two independent D entries to A x B.
    for x,y,z,w in product(range(2), repeat=4):
        if x*y*z*w == 0:   # x,y = D entries, z,w = R entries
            assert x*y <= (1-z)+(1-w)
            assert z*w <= 1-x*y <= (1-x)+(1-y)
    # Case II. t = alpha. e = ab - delta. n is the complement of the union.
    ab = (half-h)*(half+h)
    equal(ab-(half+t)*(half-t), (t-h)*(t+h))
    assert (Q(5,4)/2-half)**2 == Q(1,64)
    equal(p*(b-q)+q*(a-p), p*b+q*a-2*p*q)
    l = p+q
    equal(p*(b-q)+q*(a-p)-l/8,
          p*(b-Q(3,8))+q*(a-Q(3,8))+(p-q)**2/2+l*(half-l)/2)
    e = m+n
    equal(16*e**2-p*q, ((8*e-l)*(8*e+l)+(p-q)**2)/4)
    equal(e/4-16*e**2, 16*e*(Q(1,64)-e))
    equal(ab**2-(ab-m)**2, 2*ab*m-m*m)
    equal(m/2-2*ab*m, 2*h*h*m)
    equal(half+t-ab-m-p*q, Q(1,4)+t-m-p*q+h*h)
    # sqrt(m/2) < 3t/4 and m+pq <= 5t^2/4
    assert Q(3,4)**2 > half and Q(3,4)+Q(5,4)*Q(1,8)<1
    equal(2*m-u, 4*(m/2-u*v)+4*u*(v-Q(1,4)))   # v is larger
    equal(ab+(half+h)**2, half+h)
    equal(Q(13,4)*e-3*m-p*q, 3*n+e/4-p*q)
    equal(t-h-4*e, (t-h)*(1-4*(t+h))+4*((t-h)*(t+h)-e))
    assert Q(13,4)<4 and 4*(Q(1,8)+Q(1,8))==1
    # Shape of the frontier, equality up to the positive root.
    y = s
    equal(1-y*y+y*y, 1)
    equal(y+(1-y*y)**2-1, y*(1-y)*(1-y-y*y))
    equal((2*y+1)**2-5, 4*(y*y+y-1))
    # Equality in the two cuts. At s = 1/2+t the larger class has mass
    # s exactly when h=t. Increasing either positive coordinate is strict.
    equal(s-s*(1-s), s**2)
    equal(ab-(half+t)*(half-t), (t-h)*(t+h))
    equal(t-h-Q(13,4)*(t-h)*(t+h), (t-h)*(1-Q(13,4)*(t+h)))
    assert Q(13,4)*Q(1,4)<1 and (2+2*Q(1,8))**2>5
    equal((s+u)**2-s**2, u*(2*s+u))
    equal((5*s-1)/8+Q(5,8)*(1-s), half)
    for Y in ({0}, {1}, {0,1}, set()):
        assert compatible(pairs(2)-set(product(Y, repeat=2)),set(product(range(2),Y)))
    # Reverse-arc and misaligned-cut implications, independent of atom sizes.
    for R,S,revR,revS,c,d in product(range(2),repeat=6):
        if R*revS and not (c and not d): continue   # D'(x,y)
        if revR*S and not (d and not c): continue   # D'(y,x)
        assert int(c==d) <= 1-R*S+(1-revR)*(1-revS)
        assert revR <= 1-R*S+(1-c)*d
    print("PASS frontier identities, cut implications and boundary constants")


def boundary():
    # Exhaust the two-block structures left by equality. Both classes have
    # positive mass. Only the orientation of the strip can vary at fixed Y.
    whole = pairs(2)
    for Y in ({0}, {1}):
        other = {0, 1} - Y
        square = set(product(Y, repeat=2))
        complement = whole - square
        strips = [set(product(Y, range(2))), set(product(range(2), Y))]
        assert all(square <= S and compatible(complement, S) for S in strips)
        assert set(product(other, repeat=2)) <= complement
        for S in subsets(whole):
            if not compatible(complement, S):
                continue
            assert any(S <= strip for strip in strips)
        # Full A x B intersection, full union, missing exactly one square.
        for A, B in permutations(({0}, {1})):
            both = set(product(A, B))
            partner = (whole-complement) | both
            assert partner in strips and partner & complement == both
    print("PASS boundary block forms, strip orientations and forced internal squares")


orders = list(permutations(range(3)))
edges = list(combinations(range(4),2))
faces = [tuple(edges.index(e) for e in combinations(t,2))
         for t in combinations(range(4),3)]


def face_words(edges_colored):
    return {tuple(edges_colored[i] for i in face) for face in faces}


def cap_and_sampling():
    # Use the six actual pair slots, then identify each possible set of labels.
    patterns = [face_words((a,b,c,c,b,a)) for a,b,c in orders]
    assert {frozenset(set(orders)-p) for p in patterns} == {
        frozenset((o,o[::-1])) for o in orders}
    for forbidden in subsets(orders):
        allowed = set(orders)-forbidden
        bound = min(4,len(allowed))
        if len(forbidden)==2 and all(o[::-1] in forbidden for o in forbidden):
            bound=3
        for used in subsets(allowed):
            if not any(p<=used for p in patterns):
                assert len(used)<=bound
    for colors in product(range(3),repeat=3):
        image = lambda word: tuple(colors[i] for i in word)
        for palette in subsets(set(map(image,orders))):
            accepted = [o for o in orders if image(o) in palette]
            if any(face_words((a,b,c,c,b,a))<=palette for a,b,c in permutations(colors)):
                continue
            assert len(accepted)<=4
            if len(accepted)==4:
                assert len({o[1] for o in orders if o not in accepted})==2
    # Every collision pattern on six slots with distinct indices per face.
    # Canonical restricted-growth strings enumerate set partitions.
    def partitions(prefix):
        if len(prefix)==6:
            yield prefix
        else:
            for k in range(max(prefix,default=-1)+2):
                yield from partitions(prefix+(k,))
    good=0
    for row in partitions(()):
        if any(len(set(word))!=3 for word in face_words(row)): continue
        good+=1
        for i,j in combinations(range(6),2):
            if row[i]==row[j]:
                assert set(edges[i]).isdisjoint(edges[j]) and row.count(row[i])==2
    assert good==8
    x, = variables("x")  # x=1/N, expectation factor of sampled ordered triples
    equal((1-x)*(1-2*x),1-3*x+2*x*x)
    # At most 3 indices on either side of a covariance, hence 9/N.
    assert len(list(product(range(3),repeat=2)))==9
    print("PASS all labeled caps, identifications, 8 opposite-edge collision patterns")


def variation():
    a,b,c,d,u,t,h,L,T,X,Y,z = variables("a b c d u t h L T X Y z")
    # Expansion toward one active internal label. b = average one-slot section.
    path=(1-u)**3*a+3*u*(1-u)**2*b+3*u*u*(1-u)*c+u**3*d
    objective=path+L*((1-u)*t+u*h-half)
    equal(objective, a+L*(t-half)+u*(3*(b-a)+L*(h-t))+
          u**2*(3*a-6*b+3*c)+u**3*(-a+3*b-3*c+d))
    # Rearranged stationarity lower bound with the positive objective slack.
    equal(6*b-3+L*(X+2*T), 2*(3*(b-a)+L*(X-T)/2)+6*(a+L*T/2-half))
    equal(X+2*X*z,X*(1+2*z))
    equal(4*(1-(2-Y)*(1-z)/4)**2-1-Y*(1+2*z),
          Y**2/4+(2-2*Y-Y**2/2)*z+(1-Y/2)**2*z**2)
    assert 2-2*Q(3,4)-Q(3,4)**2/2>0
    equal(3*((3+z)/4)**2-1-Q(5,8)*(1+2*z), (3*z*z-2*z+1)/16)
    equal(3*z*z-2*z+1, 3*(z-Q(1,3))**2+Q(2,3))
    assert Q(3,2)**(-2)==Q(4,9)
    for k in range(1,5):
        V, = variables("V")
        equal((2-Y)*(V-X)+k*X, 4*X-(2-Y)*(X-V)-(4-k)*X)
        equal(3*V+(4*k-7)*X, 3*(3*X+V)-4*(4-k)*X)
    print("PASS active-label derivative, stationarity and product envelopes")


def cover():
    f,c0,c1,c2 = variables("f c0 c1 c2")
    A=c0*(1-f)**3+c1*f*(1-f)**2+c2*f**2*(1-f)
    equal(2*f*(1-f)-A,c0*(2*f-1)*(1-f)**2+(4-c0-c1-c2)*f*(1-f)**2+
          (2-c2)*f*(1-f)*(2*f-1))
    equal(half-2*f*(1-f),2*(f-half)**2)
    t,s,u,l,a,b,r,m = variables("t s u l a b r m")
    # Cost shift: u-(u-l)/(1-3l). Deletion uses s>t.
    equal(u*(1-3*l)-(u-l), l*(1-3*u))
    equal((a-l)+(b-l)-(1-3*l),a+b+l-1)
    # Uniform threshold theta in (0,1/2), for costs clipped to [0,1].
    # x<=1/2: lengths x (round to 1/2), 1/2-x (round to zero).
    # x>=1/2: lengths 1-x (round to 1/2), x-1/2 (round to one).
    equal(2*half*u,u)
    equal(2*(half*(1-u)+u-half),u)
    # Open/closed endpoints: small x<theta, large y>1-theta.
    # Upper endpoints in a forbidden rounded pair. At least one original
    # value is strictly below its endpoint. Write theta=(1-r)/2, 0<r<1.
    theta=(1-r)/2
    limits=[theta,1-theta,1]
    for i,j in product(range(3),repeat=2):
        if i+j<2:
            equal(1-limits[i]-limits[j],r if i==j==0 else 0)
            assert min(i,j)==0
    equal(1-(1-a)**2+b*b,2*a-a*a+b*b)
    equal(2*a-a*a+(2*(u-a))**2, 4*u*u+(2-8*u)*a+3*a*a)
    equal(2*u-u*u-(2*a-a*a+4*(u-a)**2),
          (u-a)*(2-5*u+3*a))
    assert 2-5*Q(1,3)>0
    # Assign points a descending rank by cost with continuous random tie-breaks.
    # Largest rank gives the cheapest, other two factors have mass s each.
    equal(3*Q(2,3)*(2*t*s/3-t**2/9),4*t*s/3-2*t*t/9)
    primitive=2*t*s*s/3-2*t*t*s/9
    equal(primitive.at(s=s+r)-primitive,r*(4*t*s/3-2*t**2/9)+2*t*r**2/3)
    bound=t**3/2+primitive.at(s=1)-primitive.at(s=t)
    equal(bound,2*t/3-2*t*t/9+t**3/18)
    equal(half-bound.at(t=1-m),(7*m+m*m+m**3)/18)
    equal(bound.at(t=0),0)
    equal(bound.at(t=1),half)
    # 3+1: for an accepted internal triple at most two tests pass.
    for bits in product(range(2),repeat=3):
        if not all(bits): assert sum(3*i-2 for i in bits)<=0
    equal(Q(18,7)*(7*m+m*m+m**3)/18-m,(m*m+m**3)/7)
    print("PASS C2, reweighting, half-integral rounding, continuous deletion and deficit")


def kernel_tests():
    # Four atoms in the order D, P minus D, A, U minus A.
    rect = lambda a, b: set(product(a, b))
    P, U, A, D = {0, 1}, {2, 3}, {2}, {0}
    S = rect(P, range(4))
    M = rect(P, U) | rect(U, P)
    H, L = M | rect(A, U), M - rect(A, P)
    I, J = L | rect(A, D), L - rect(U, D)
    assert all(compatible(r, S) for r in (H, L, I, J))
    for i, j, k in ((L, L, 4), (I, J, 3)):
        masks = (H, i, j)
        witnessed = {o for o in orders if triangles(4, *(masks[m] for m in o))}
        expected = {(1,2,0), (2,1,0)}
        if k == 3:
            expected.add((1,0,2))
        assert witnessed == expected and len(witnessed) == 6-k
        assert not all(o[::-1] in witnessed for o in witnessed)

    e, Y, X = variables("e Y X")
    p, u = half+e**2, half-e**2
    weights = (e**2, half, e, u-e)
    delta = lambda r: 2*sum(weights[i]*weights[j] for i, j in r)-1
    equal(delta(S), 2*e**2)
    equal(delta(H), 2*e*u-4*e**4)
    equal(delta(L), -2*e*p-4*e**4)
    equal(delta(I), delta(L)+2*e**3)
    equal(delta(J), delta(L)-2*(u-e)*e**2)
    # Leading terms of the two strict violations at zero.
    for k, r in ((4,L), (3,J)):
        residual = 3*delta(r)+(4*k-7)*delta(H)
        assert residual.terms[('e',)] == 4*k-10 > 0
        assert () not in residual.terms

    # A missing order on the three choices of the P vertex covers
    # exactly the three possible nonempty blocks in each slot.
    for i, j in combinations(range(3), 2):
        assert {(v[i],v[j]) for v in permutations((0,0,1))} == {(0,0),(0,1),(1,0)}
    equal(2*6*((1+Y)/2)*((1-Y)/2)-3, -3*Y**2)
    equal((3-Y)*(3*X+3*Y**2)-8*X, X*(1-3*Y)+3*(3-Y)*Y**2)
    equal(1-3*Y+15*Y**2,15*(Y-Q(1,10))**2+Q(17,20))
    # Neither an empty half square nor a strip is forced.
    S = rect({0,2},{0,2}) - {(0,0)}
    H = rect({0,1},range(3)) | rect(range(3),{1})
    assert compatible(H,S)
    w = (60,5,35)
    assert [sum(w[i]*w[j] for i,j in r) for r in (S,H)] == [5425,6675]
    assert {x for x,y in H} == {y for x,y in H} == set(range(3))
    assert {x for x in range(3) if (x,x) not in H} == {2}
    print("PASS small-excess obstructions, empty-square bound and noncanonical masks")


if __name__ == "__main__":
    identities()
    boundary()
    cap_and_sampling()
    cover()
    variation()
    kernel_tests()
