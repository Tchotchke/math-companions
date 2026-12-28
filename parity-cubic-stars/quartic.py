"""Standalone exact replay. No numerical packages, floating point or solver."""
if not __debug__:
    raise RuntimeError("verification requires Python assertions")
from fractions import Fraction as F
from itertools import product, combinations
from math import comb
import boxes

def polynomial(fn,n,start,strict=False):
    """fn(1/r)*r^n is polynomial of degree <=n. Check its Newton expansion
    at r=start for all integer r>=start."""
    vals=[r**n*fn(F(1,r)) for r in range(start,start+n+1)]
    assert not strict or vals[0]>0
    while vals:
        assert vals[0]>=0,vals
        vals=[b-a for a,b in zip(vals,vals[1:])]

def constants():
    R=boxes.R
    assert R==22 and boxes.K==10**6
    H=lambda q:1-6*q+15*q*q-13*q**3
    h=lambda q:24-60*q+52*q*q
    M=lambda q:19-57*q+52*q*q
    for q in map(F,range(5)):
        assert 4*(1-H(q))==q*h(q)
        assert 1-(1-F(25,3)*q)**3-q*M(q)==q*(6-F(454,3)*q+F(14221,27)*q*q)
        assert M(q)==h(q)-5+3*q
        assert all(h(q)-a+3*q==24-a-57*q+52*q*q for a in (4,3))
        assert h(q)-7+6*q==17-54*q+52*q*q
        assert H(q)-(1-3*q)**2==q*q*(6-13*q)
    for f,n in [(H,3),(lambda q:6-13*q,1),(lambda q:24-h(q),2),
                (lambda q:19-M(q),2),(lambda q:1-19*q,1),
                (lambda q:2-3*q,1),(lambda q:1-F(5,2)*q,1),
                (lambda q:1-F(25,3)*q,1),
                (lambda q:1-(1-F(25,3)*q)**3-q*M(q),3)]:
        polynomial(f,n,R,f(0)!=0 or n==3)
    assert 2*F(14221,27)/R < F(454,3)
    for i,eta in enumerate((F(7,4),F(11,5))):
        p,b,_=boxes.cases[i]
        q=F(1,22)
        assert 1-(5+eta)*q+F(13,2)*q*q-F(p+b,boxes.K)==[F(37,60500),F(19,121000)][i]
        polynomial(lambda q:1-(5+eta)*q+F(13,2)*q*q-F(p+b,boxes.K),2,R,True)
    # Two-layer triple proof after degree normalization.
    for f in (lambda q:F(9,4)*(9-9*q),lambda q:F(5,6)*(25-27*q),
              lambda q:F(1,2)*(25-27*q)-2):
        polynomial(lambda q:1-2*q-q*f(q),2,R,True)
    for a,b in product(map(F,range(3)),repeat=2):
        assert F(5,2)*a*a+F(5,3)*b*b-(a-b)**2==(3*a+2*b)**2/6
    # Exact parity construction polynomial and normalizations.
    for k in range(1,6):
        r=2*k
        assert sum(comb(k,j)*2**j*m for j,m in enumerate([0,1,14,36,24]) if j<=k)==r**4*H(F(1,r))
    for r in range(2,15,2):
        words=product(range(r),repeat=4)
        count=sum(all(z[j]!=(z[i]^((j-i-1)%2)) for i,j in combinations(range(4),2)) for z in words)
        assert F(count,r**4)==H(F(1,r))
    # r=20 obstruction for the separate role prices.
    q=F(1,20)
    a,x=F(8),F(1)
    u=a-1
    N=3*a-3*q*a*a+q*q*a**3
    assert 3*a==24<25 and 0<x<=min(a,11)
    assert a<=N==F(392,25)<M(q)==F(407,25)
    assert x<=M(q)+1-N==F(8,5)
    assert F(5,8)*q*a<F(1,3) and u*u/(2*(a+1))>=u*u/(2*(a+2))
    C=1-F(27,4)*q+F(13,2)*q*q
    lhs=q*((1-F(5,2)*q)*3*u*u-q*u**3+F(9,2)*q*a*(u-F(1,2)))
    rhs=C*(u/2+u*u/(a+1))
    assert lhs==F(4927,800) and rhs==F(29141,4800)
    assert lhs-rhs==F(421,4800)
    print('Links, reciprocal bounds and cutoffs OK. r=20 local prices fail at (8,8,8), x=1 by 421/4800')

def patterns():
    E=list(combinations(range(4),2))
    def deg(mask):
        return [sum(i in e for j,e in enumerate(E) if mask>>j&1) for i in range(4)]
    ids=range(64)
    size=lambda i:bin(i).count('1')
    trees={i:F(3,4) if max(deg(i))==2 else F(1) for i in ids if size(i)==3 and min(deg(i))}
    triangles=[i for i in ids if size(i)==3 and not min(deg(i))]
    squares=[i for i in ids if deg(i)==[2]*4]
    paths=[i for i in trees if trees[i]<1]
    assert len(trees)==16 and len(triangles)==4 and len(squares)==3 and len(paths)==12
    assert all(sum(t&s==t for s in squares)==1 for t in paths)
    assert all(sum(t&s==t for t in paths)==4 for s in squares)
    assert sum(trees.values())==13
    for i in ids:
        k=size(i)
        a=sum(i&t==t for t in triangles)
        slack=1-k+comb(k,2)-sum(v for t,v in trees.items() if i&t==t)-int(i==0)
        for c in [F(5,8),F(1)]:
            assert slack>=a*(1-c*(k-3))
    for i,j in enumerate(E):
        assert sum(v for t,v in trees.items() if t>>i&1)==F(13,2)
        assert sum(i!=k for k in range(6))==5
        for k,e in enumerate(E):
            if k==i or not set(j)&set(e):continue
            assert sum(v for t,v in trees.items() if (t>>i)&(t>>k)&1)==F(5,2)
            # k middle, i leaf. Each ordered incident pair occurs once.
            assert sum((t>>i)&(t>>k)&1 for t in paths if all(deg(t)[l]==2 for l in e))==1
    # Layer b-1 at the earlier endpoint, a at the later. Price roles.
    roles=[[],[],[]]
    for i,labels in enumerate([(0,3,4),(1,2,5),(2,1,5),(0,3,4)]):
        nbr=sorted((j for j in range(4) if j!=i), key=lambda j:abs(i-j))
        assert sorted(labels)==sorted(boxes.roles[1 if i in (0,3) else 2])
        for j,role in zip(nbr,labels):
            layer=j-1 if i<j else j
            roles[layer].append(role)
            assert (role<3)==(abs(i-j)==1)
    assert [sorted(s) for s in roles]==[sorted(boxes.roles[j]) for j in (0,-1,0)]
    # Constant, linear and quadratic coefficients of pattern expansion.
    for x,y,z in product(map(F,range(4)),repeat=3):
        for q in map(F,range(4)):
            assert (q+x)*(q+y)*(q+z)==q**3+q*q*(x+y+z)+q*(x*y+y*z+z*x)+x*y*z
            assert (q+x)*(q+y)==q*q+q*(x+y)+x*y
            assert 1-(1-q*x)*(1-q*y)*(1-q*z)==q*(x+y+z-q*(x*y+y*z+z*x)+q*q*x*y*z)
            assert x*y-q*(x+y)+q*q==(x-q)*(y-q)
    print('64 patterns, path weights, incidence roles and expansions OK')

def audit54():
    # Interpolation on degree-bounded identity grids. s=u+v, U=X/q,V=Y/q.
    for u,v in product(map(F,range(-1,3)),repeat=2):
        s=u+v
        assert (s-1)*(s*s+2*s+2)==(s+1)*s*s-2
        assert s*s+2*s+2-u*u-v*v==2*(1+u)*(1+v)
        assert 10*s-u*u-v*v==u*(10-u)+v*(10-v)
        assert (u+v)**2==u*u+v*v+2*u*v
        assert (u+v+2)*(u*u+v*v)==3*(u*u+v*v)+(s-1)*(u*u+v*v)
        assert 9*(u-v)**2+12*u*v-8*u*u==(u-3*v)**2
        assert 2*(u*v)-u*u-v*v==-(u-v)**2
        # Positive tail of phi against -v, 0<=v<=1<=u.
        assert u-F(1,2)+v*v/2-u*v==(u-1)*(1-v)+(1-v)**2/2
        assert F(9,4)*u*u-2*(1+u)*(u-F(1,2))==(u-2)**2/4
        for m in map(F,range(4)):
            assert (u-m)**2+(v-m)**2+2*(u-m)*(v-m)==(s-2*m)**2
            assert (u-1)**2-(v-1)**2==(u-v)*(u+v-2)
            assert (u-m)**2-u*(u-2*m)==m*m
    assert F(2*(1+1),2)<=F(9,4) and F(9,4)<=3
    assert 3*4==12 and 2*11==22 and 2*(19+11-2)==56 and 12+max(22,56)==68
    assert F(9,8)*12+max(F(9,8)*22,22)==F(153,4)
    assert F(3,4)*3+F(1,2)==F(11,4)
    assert F(11,5)<4
    polynomial(lambda q:F(1,3)-19*q+57*q*q-52*q**3,3,54,True)
    polynomial(lambda q:1-(1-F(22,3)*q)**3-19*q,3,54,True)
    def margin(q):
        return 1-5*q+F(13,2)*q*q-(1-F(5,2)*q)*F(153,4)*q-4*q-F(11,4)*68*q*q
    assert margin(F(1,54))==F(2237,23328)
    polynomial(margin,2,54,True)
    print('Independent r >= 54 constants, square identities and branch checks OK')

def algebra():
    # Validate the integer position expression against a direct rational expansion.
    R,S=boxes.R,boxes.S
    assert S%1024==0 and R>19
    # Endpoint and middle bounds for the two mean regimes and for x.
    for q in map(F,range(4)):
        e=3-3*q
        h=24-60*q+52*q*q
        assert h-e-2==19-57*q+52*q*q
        assert h-2*e-1==17-54*q+52*q*q
        assert h-e-4==17-57*q+52*q*q
        assert h-e-1==20-57*q+52*q*q
    for a,b,c in product(map(F,range(4)),repeat=3):
        # Increments of the monotone box tests, and pair product split.
        assert a+b-2*a*b/R==a*(1-b/R)+b*(1-a/R)
        assert 1-(a+b)/R+a*b/R**2==(1-a/R)*(1-b/R)
        assert (a+b)**2-4*a*b==(a-b)**2
        assert (c-2*a)**2==c*c-4*a*(c-a)
        assert (a-b)**2+2*c*(a-b)==(a+c-b)**2-c*c
        for k in (1,2,3):
            assert (a-k)**2==a*(a-2*k)+k*k
        for k in (F(1,2),F(1),F(2),F(4)):
            assert (k*k*a+2*b-2*k*c)/k==k*a+2*b/k-2*c
    for t in (F(0),F(1,4),F(2),F(9)):
        for z in (F(1),F(2),F(3)):
            # J lies above its support at z, after clearing t.
            for k in (1,2,3):
                assert (t-k)**2-t*((1-k*k/(z*z))*t+2*k*(k/z-1))==k*k*(t-z)**2/(z*z)
    for v in product((0,S//4,S,2*S,9*S,12*S,19*S),repeat=3):
        t=[F(i,S) for i in v]; x,y,z=[i-1 for i in t]
        def phi(a):return a*a/2 if a<=1 else a-F(1,2)
        T=sum(
            max(F(0),F(5,8*R)*t[j]-F(1,3))*t[j-1]*t[j-2] for j in range(3))
        B=x*y+y*z+x*z
        U=sum((sum(t)-a)*phi(a-1) for a in t)
        val=max((B+T)/(2*R),((R-F(5,2))*B+R*T-x*y*z+F(3,4)*U)/(R*R))
        assert 0<=boxes.score(*v)-val*24*R*R*S**3<1
    # A concave quadratic with vertex before 1 is bounded by half
    # its linear coefficient on [0,1] when that coefficient is positive.
    for x,y in product(map(F,range(3)),repeat=2):
        assert x*y-x*y*y/2==x/2-x*(1-y)**2/2
        assert x*x+y*y-2*x*y==(x-y)**2
        assert (x-1)**2+(y-1)**2+2*(x-1)*(y-1)==(x+y-2)**2
    assert F(5,8*R)*(1+F(1,1024))<F(1,3)
    assert all(F(1,R)<F(1,b) for b in (19,5))
    print('tangent, degree scaling and exact position formula OK')
