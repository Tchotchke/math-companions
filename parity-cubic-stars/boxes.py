"""Rational certificate for the two local inequalities in the four-position bound."""
from functools import lru_cache
from itertools import product
from fractions import Fraction as F

R = 22
K = 10**6

S = 2**23
cuts = [0,S//2,3*S//4,S,3*S//2,2*S,5*S//2,3*S,4*S,5*S,6*S,7*S,8*S,10*S,12*S,16*S,19*S]
roles={0:(0,1,4,5),-1:(2,2,3,3),1:(0,3,4),2:(1,2,5)}
cases=[
(370151,335849,[
    [100000, 100000, 25369, 22402, 11292, 21707, 100000, 14105, 28453, 19549, 0, 0, 0, 0, 0, 0],
    [9644, 100000, 43728, 26210, 52994, 27355, 100000, 56605, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 100000, 32376, 44563, 13840, 34818, 86411, 22959, 11899, 38165, 0, 0, 0, 0, 0, 0],
    [21405, 0, 42838, 73212, 83459, 0, 88781, 2432, 21845, 0, 8941, 1682, 2131, 0, 0, 0],
    [5166, 42923, 78468, 70768, 88540, 0, 0, 71013, 0, 0, 3367, 3544, 2261, 0, 0, 0],
    [8252, 0, 54614, 72768, 83810, 0, 54811, 35892, 0, 0, 0, 14989, 0, 7050, 0, 0],
]),
(351556,334444,[
    [101000, 101000, 48678, 27273, 8353, 30758, 58917, 43338, 30479, 0, 0, 0, 0, 0, 0, 0],
    [0, 101000, 38350, 43594, 17063, 63741, 101000, 29828, 0, 18839, 0, 0, 0, 0, 0, 0],
    [5271, 101000, 40905, 28412, 48654, 11755, 90454, 33886, 15854, 9986, 0, 0, 0, 0, 0, 0],
    [8956, 21105, 36873, 68496, 89761, 0, 83200, 0, 27737, 0, 4841, 0, 5037, 0, 0, 0],
    [5143, 74427, 42809, 61552, 101000, 0, 76041, 1616, 27405, 0, 5068, 2040, 0, 0, 0, 0],
    [12512, 3284, 48888, 69780, 85926, 0, 41616, 44529, 0, 4873, 5578, 0, 0, 0, 0, 0],
]),
]
@lru_cache(None)
def spline(j,t):
    """Return K*S^2 times the value at t/S, K*S times the derivative."""
    v = g = 0
    for a,b,c in zip(cuts,cuts[1:],coefs[j]):
        if b<=S:
            h,k = max(b-t,0),max(a-t,0)
            g -= 2*c*(h-k)
        else:
            h,k = max(t-a,0),max(t-b,0)
            g += 2*c*(h-k)
        v += c*(h*h-k*k)
    return v,g

def layer(lo,hi,mode):
    u,v,w,y=roles[mode]
    a,b,c = [(x+2*y+2)//3 for x,y in zip(lo,hi)]
    # Twice the RHS in units of K*S^2. Affine lower supports of J.
    # Downward rounding of both coefficients is safe on nonnegative inputs.
    lin=[0]*3
    base=0
    for h,k,m,idx in ((P,2,a+b,(0,1)),(P,2,a+c,(0,2)),(Q,1,a,(0,)),(Q,3,a+b+c,(0,1,2))):
        base += (2*h*k*S*S*(k*S-m))//m
        slope = (h*S*(m*m-k*k*S*S))//(m*m)
        for j in idx: lin[j]+=slope
    return base + sum(min(l*x-2*(spline(w if j==1 else y,x)[0] if j else spline(u,x)[0]+spline(v,x)[0])
                          for x in (lo[j],hi[j])) for j,l in enumerate(lin)) >= 0

def phi(x):
    return x*x if x<=S else S*(2*x-S)   # 2*S^2 phi
def sums(a,b,c):
    return a+b+c, a*b+a*c+b*c, a*b*c
@lru_cache(500000)
def score(a,b,c):
    # upper bound in units of 24 R^2 S^3
    x,y,z=a-S,b-S,c-S
    B=x*y+y*z+z*x
    l=(b+c)*phi(x)+(a+c)*phi(y)+(a+b)*phi(z)
    tri=sum(max(15*i-8*R*S,0)*j*k for i,j,k in ((a,b,c),(b,c,a),(c,a,b)))
    t=24*R*S*B+tri
    return max(t-60*S*B-24*x*y*z+9*l,(t+1)//2)

def pos(lo,hi,m):
    # m = number of internal tests, internal coordinates first
    if sum(lo)>=25*S:return True
    mid=tuple((a+b)//2 for a,b in zip(lo,hi))
    s,p,h=sums(*lo)
    # U(q) monotone in each entry. Check q endpoint on whole box
    # by monotonicity of p-2h/R in its three arguments.
    sharp=R*S*p-2*h >= 60*R*S**3
    if sharp and (s-(19-2*case)*S)*R*R*S*S+((57-3*case)*S*S-p)*R*S+h-52*S**3>0:return True
    def cap(v):
        s,p,h=sums(*v)
        return ((19+m)*S-s)*R*R*S*S+(p-57*S*S)*R*S-h+52*S**3
    # cap(v)/dr is an upper bound on S times the normalized minimum.
    dr=R*R*S*S
    maximum=cap(mid)//dr if sharp else 21*S
    intercept=0
    slope=[]
    extra=0
    for j,z in enumerate(mid):
        t=min(maximum,z) if j<m else z
        t=max(0,t)
        f,g=spline(roles[m][j],t)
        intercept+=f-t*g
        # At internal slots only, choose the stronger of two substitutions
        # at the midpoint. Either one is valid at all feasible points.
        if t<z:
            extra+=L*S-g
            g=L*S
        slope.append(g)
    for v in product(*zip(lo,hi)):
        lower=dr*(intercept+sum(g*x for g,x in zip(slope,v)))
        if extra:lower-=extra*cap(v)
        if 24*lower<K*S*score(*v):return False
    return True

def visit(mode):
    stack=[((0,0,0),((11 if mode<=0 else 19)*S,19*S,19*S))]
    count=0
    radius=S//1024
    while stack:
        lo,hi=stack.pop()
        if mode==-1 and lo[1]>hi[2]:continue
        count+=1
        if max(hi)<=S+radius and min(lo)>=S-radius:continue
        certified = layer(lo,hi,mode) if mode<=0 else pos(lo,hi,mode)
        if certified:continue
        j=max(range(3),key=lambda k:hi[k]-lo[k])
        mid=(hi[j]+lo[j])//2
        if hi[j]-lo[j]<=4:
            raise ValueError(mode,lo,hi,tuple(str(F(x,S)) for x in lo))
        stack.append((lo[:j]+(mid,)+lo[j+1:],hi))
        stack.append((lo,hi[:j]+(mid,)+hi[j+1:]))
    return count


def select(i):
    global case,P,Q,L,coefs
    case=i
    P,Q,coefs=cases[i]
    L=(P+Q)//2
    spline.cache_clear()


def orthant(poly):
    """Verify a homogeneous quadratic on the nonnegative orthant.
    Check positivity on simplex faces by the bordered stationary system."""
    from mean import solve
    from itertools import combinations
    e=[[int(i==j) for i in range(3)] for j in range(3)]
    h=[[poly([x+y for x,y in zip(v,w)])-poly(v)-poly(w) for v in e] for w in e]
    for size in range(1,4):
        for I in combinations(range(3),size):
            sol=solve([[h[i][j] for j in I]+[-1,0] for i in I]+[[1]*size+[0,1]])
            if sol and min(sol[:-1])>=0: assert sol[-1]>0

def local():
    eps=F(1,1024)
    assert len(coefs)==6 and cuts[0]==0 and cuts[-1]==19*S
    assert cuts[2]<S-S//1024 and cuts[3]==S and cuts[4]>S+S//1024
    assert all(a<b for a,b in zip(cuts,cuts[1:]))
    assert all(len(row)==len(cuts)-1 and min(row)>=0 for row in coefs)
    assert all(spline(j,S)==(0,0) for j in range(6))
    assert 2*L==P+Q and min(P,Q)>0
    assert all(spline(j,19*S)[1]<=L*S for j in range(3))
    for mode,ids in roles.items():
        for sides in product([0,1],repeat=3):
            def form(w):
                x,y,z=(a*(2*d-1) for a,d in zip(w,sides))
                sq=(x*x,y*y,z*z)
                if mode<=0:
                    u,v,b,c=ids
                    cost=((coefs[u][2+sides[0]]+coefs[v][2+sides[0]])*x*x+
                          coefs[b][2+sides[1]]*y*y+coefs[c][2+sides[2]]*z*z)
                    val=P*F(1,2)*((x+y)**2+(x+z)**2)+Q*(x*x+F(1,3)*(x+y+z)**2)
                    return val/(2*(1+eps))-cost
                cost=sum(coefs[j][2+d]*a for j,d,a in zip(ids,sides,sq))
                err=(F(3,4)*(1+eps)+eps/3)*sum(sq)
                return cost-F(K,R*R)*((R-F(5,2))*(x*y+y*z+z*x)+err)
            orthant(form)


def verify():
    total=0
    for i in range(2):
        select(i)
        local()
        counts=tuple(visit(m) for m in (0,-1,1,2))
        assert counts==[(23707,12548,6579,7553),(29359,17427,4441,5697)][i]
        print('Case %d: 32 local forms, boxes (A/C, B, endpoint, middle) %s' % (i,counts))
        total+=sum(counts)
    assert total==107311
    print('All 107311 subdivision boxes verified')

if __name__=='__main__':verify()
