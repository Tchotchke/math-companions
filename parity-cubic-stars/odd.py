"""Integer and rational replay for the odd-order proof. No external packages."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb

V = range(4)
EDGES = list(combinations(V, 2))
TRI = [sum(1 << EDGES.index(e) for e in combinations(t, 2))
       for t in combinations(V, 3)]
CYC = [sum(1 << i for i, e in enumerate(EDGES) if len(set(e) & set(t)) == 1)
       for t in EDGES[:3]]
def pc(m):
    return bin(m).count('1')

def forest(m):
    return all(m & t != t for t in TRI+CYC)

# On a word of failure mask m evaluate either full IE or the truncated F.
def ie(m, full):
    return sum((-1)**pc(j) for j in range(64) if j & m == j and
               (full or forest(j) or j in CYC))

SCORE = [tuple(ie(m,full) for full in [True,False]) for m in range(64)]
def fail(seq):
    # Each position uses A,B,C in order of increasing neighbor.
    return sum(1 << k for k,(i,j) in enumerate(EDGES)
               if seq[i] is not None and seq[j] is not None and seq[i][j-1]==seq[j][i])

def support(r, inv=False):
    p = [1,2,0]+[3+(j^1) for j in range(r-3)] if r>3 else [1,0,2]
    return [(i,p[i],i if inv else p[p[i]]) for i in range(r)]

def coeff(r,inv=False):
    """Both gradients, numerators in powers 0..3 of x (r=3 uses 3,3,1).
    For a fixed tag, expand the word score as a function of which of
    the three tag comparisons fail, in the multilinear indicator basis.
    A subset forces those tag coordinates; all other coordinates are free.
    """
    base=support(r,inv)
    table=defaultdict(lambda:[0]*8)
    for h in V:
        bits=[1 << k for k,e in enumerate(EDGES) if h in e]
        weights={}
        for m in range(64):
            if m & sum(bits):
                continue
            W=[]
            for j in range(8):
                vals=[0,0]
                for k in range(8):
                    if k & j == k:
                        w=SCORE[m+sum(b for a,b in enumerate(bits) if k>>a & 1)]
                        for t in range(2):
                            vals[t]+=(-1)**pc(k^j)*w[t]
                if any(vals):
                    W.append((j,*vals))
            weights[m]=W
        for inds in product(range(r),repeat=3):
            others=[base[i] for i in inds]
            seq=others[:h]+[None]+others[h:]
            target=[b[h-(i<h)] for i,b in enumerate(others)]
            k=sum(i<3 for i in inds) if r>3 else 0
            factor=1 if r>3 else 3**sum(i<2 for i in inds)
            for mask,u,v in weights[fail(seq)]:
                row=table[tuple(target[i] if mask>>i & 1 else -1 for i in range(3))]
                row[k]+=factor*u
                row[k+4]+=factor*v
    out={}
    for tag in product(range(r),repeat=3):
        rows=[table[key] for key in product(*[(-1,a) for a in tag])]
        out[tag]=tuple(map(sum,zip(*rows)))
    return out

def cubic(s):
    return (3*s*s+1, -3*s*s+9*s+3, -9*s, -5)

def evaluate(p,x):
    y=0
    for a in reversed(p):
        y=y*x+a
    return y

def isolate(r):
    l,h=F(4,5),F(1)
    c=cubic(r-5)
    for _ in range(80):
        x=(l+h)/2
        if evaluate(c,x)>0:
            l=x
        else:
            h=x
    assert evaluate(c,l)>0>evaluate(c,h)
    return l,h

def numerator(t):
    return (t**4-6*t**3+15*t*t-13*t, 12*t*(t*t-3*t+3),
            36*t*(t-1),36*t,12)

def root_identities():
    # Interpolation grids exceed the degree in each variable (<= 5).
    for s in range(7):
        t=s+2
        n=numerator(t)
        c=cubic(s)
        r=t+3
        assert evaluate(n,1)==r**4-6*r**3+15*r*r-13*r-3
        for x in range(7):
            derivative=evaluate([j*m for j,m in enumerate(n) if j],x)
            assert (t+3*x)*derivative-12*evaluate(n,x)==12*t*evaluate(c,x)
            y=x-1
            assert evaluate(c,x)==-1-(3*s*s+9*s+12)*y-(9*s+15)*y*y-5*y**3
        assert evaluate(c,0)==3*s*s+1 and evaluate(c,1)==-1
        assert evaluate(c,F(4,5))==F(3,5)*s*s+F(36,25)*s+F(21,25)
        assert evaluate(c,F(9,10))==F(3,10)*s*s+F(81,100)*s+F(11,200)
    # Reduced rational candidates for y have numerator +-1, denominator 1 or 5.
    for y in (-1,1,F(-1,5),F(1,5)):
        x=1+y
        coeffs=[1+3*x-5*x**3,9*x*(1-x),3*(1-x)]
        assert coeffs[0]!=0 and all(a*coeffs[0]>=0 for a in coeffs)
    assert 2*3>4 and 3*F(9,10)**3>2

def rooted(k,s,x):
    # Variable part of the forest gradient, all weights unnormalized.
    W=[x]*k+[1]*(3-k)
    M=s+2+3*x
    m2=s+2+3*x*x
    return 4*((m2-M*M)*sum(W)+M*(2*sum(w*w for w in W)
              +sum(a*b for a,b in combinations(W,2)))
              -3*sum(w**3 for w in W)-sum(a*a*b for a,b in permutations(W,2))
              -W[0]*W[1]*W[2])

def from_forests(k,s,x):
    W=[x]*k+[1]*(3-k)
    total=0
    for mask in range(1,64):
        if not forest(mask):
            continue
        nbr=[[] for _ in V]
        for a,(i,j) in enumerate(EDGES):
            if mask>>a & 1:
                nbr[i].append(j)
                nbr[j].append(i)
        def size(i,parent):
            return 1+sum(size(j,i) for j in nbr[i] if j!=parent)
        for h in V:
            if not nbr[h]:
                continue
            term=(-1)**pc(mask)
            for i in nbr[h]:
                term*=W[i-(i>h)]**size(i,h)
            if size(h,-1)==2:
                term*=s+2+3*x**2 if pc(mask)==2 else (s+2+3*x)**2
            if size(h,-1)==3:
                term*=s+2+3*x
            total+=term
    return total

def cycle_scores(inv):
    # One r=9 representative for every choice of <=3 distinct paired blocks.
    # For fixed tag position h and cycle mask count closures keyed by tag.
    base=support(9,inv)
    scores=Counter()
    for h in V:
        for seq in product(base,repeat=3):
            others=list(seq)
            m=fail(others[:h]+[None]+others[h:])
            target=[b[h-(i<h)] for i,b in enumerate(others)]
            for cyc in CYC:
                inc=[i for i,(u,v) in enumerate(EDGES) if h in (u,v)]
                if cyc & ~(m+sum(1<<a for a in inc)):
                    continue
                free,=[i for i,a in enumerate(inc) if not (cyc>>a & 1)]
                for val in range(9):
                    tag=target.copy()
                    tag[free]=val
                    scores[tuple(tag)]+=1
    assert all(scores[a]==(8 if a[0]<3 else 12) for a in base)
    expected=([[2,2,4],[8,4,5],[4,5,2]] if inv else [[4,4,3],[5,4,8],[5,0,3]])
    assert [[scores[0,i,j] for j in range(3)] for i in range(3)]==expected
    top=[max(scores[tag] for tag in product(range(9),repeat=3)
             if sum(i<3 for i in tag)==k and tag not in base) for k in V]
    assert top==[4,4,3,5]
    return scores

def gap_table():
    # Degree <=3 in each variable. The check is polynomial, not a mesh bound.
    for s,h in product(range(5),repeat=2):
        x=1-h
        b=[4,4,3*x**3,5*x**3]
        bound=[4+h*(48-60*h+20*h*h+s*(36-36*h)+12*s*s),
               4+h*(24-32*h+8*h*h+s*(24-20*h)+8*s*s),
               5+h*(9-13*h+3*h*h+s*(12-8*h)+4*s*s),3*x**3]
        for k in V:
            assert rooted(k,s,x)==from_forests(k,s,x)
            assert rooted(3,s,x)+8*x**3-rooted(k,s,x)-b[k]==bound[k]
        assert rooted(3,s,x)+8*x**3-rooted(0,s,x)-12==4*evaluate(cubic(s),x)
    for a,b,c,d in [(48,60,36,36),(24,32,24,20),(9,13,12,8)]:
        assert 10*a>b and 10*c>d

def finite_gradients():
    # Additional check of the minimum gaps, scaled by r^3 and then by 10^6.
    display={5:(6825284,2655319),7:(6368905,2875627),
             9:(6328589,2937371),11:(6323796,2962395)}
    for inv in (False,True):
        scores=cycle_scores(inv)
        for r in (3,5,7,9,11):
            if r==3 and inv:
                continue
            base=support(r,inv)
            hist=Counter()
            # Direct enumeration of the six comparisons on the support.
            for seq in product(base,repeat=4):
                a,b,c,d=seq
                ok=(a[0]!=b[0] and a[1]!=c[0] and a[2]!=d[0] and
                    b[1]!=c[1] and b[2]!=d[1] and c[2]!=d[2])
                m=fail(seq)
                assert ok==(m==0)
                if r>3:
                    assert all(m & tri != tri for tri in TRI)
                if ok:
                    hist[sum(w[0]<(3 if r>3 else 2) for w in seq)]+=1
            g=coeff(r,inv)
            if r==3:
                assert F(sum(v*3**k for k,v in hist.items()),7**4)==F(54,343)
                assert {g[tag][0] for tag in base}=={216}
                assert max(g[tag][0] for tag in g if tag not in base)==180
                print('r=3: 54/343, full gradient numerators 216 vs <=180')
                continue
            assert tuple(hist[k] for k in range(5))==numerator(r-3)
            c=cubic(r-5)
            lo,hi=isolate(r)
            assert lo>F(9,10)
            def zero(p):
                return all(u*c[-1]==v*p[-1] for u,v in zip(p,c))
            def lower(p):
                return sum(u*(lo if u>=0 else hi)**j for j,u in enumerate(p))
            for a in base:
                assert g[a][:4]==g[a][4:]
            for j in (0,4):
                diffs={tuple(u-v for u,v in zip(g[base[0]][j:j+4],row[j:j+4]))
                       for tag,row in g.items() if tag not in base}
                lower_min=min(lower(p) for p in diffs)*(F(r)/(r-3+3*hi))**3
                upper_min=min(-lower([-u for u in p]) for p in diffs)*(F(r)/(r-3+3*lo))**3
                center=display[r][j//4]
                assert 2*center-1<2000000*lower_min<=2000000*upper_min<2*center+1
                for a in base:
                    assert zero([u-v for u,v in zip(g[base[0]][j:j+4],g[a][j:j+4])])
                tight=0
                for p in diffs:
                    assert lower(p)>2*((r-3+3*hi)/r)**3
                    gap=(*p[:3],p[-1]-3)
                    assert zero(gap) or lower(gap)>0
                    tight+=zero(gap)
                if j==4:
                    assert tight>0
            # Independent rooted-forest formula cross-check for the whole
            # tagged alphabet whenever it fits in the representative set.
            if r<=9:
                for x in range(4):
                    common=evaluate(g[base[0]][4:],x)-rooted(3,r-5,x)-8*x**3
                    for a,row in g.items():
                        k=sum(i<3 for i in a)
                        assert evaluate(row[4:],x)==common+rooted(k,r-5,x)+scores[a]*(x**3 if k>=2 else 1)
            print('r=%d, inverse=%s: %d full and F derivatives, gaps >=3v^3'%(r,inv,len(g)))

def perturbation():
    # Change the C coordinate of the first 3-cycle atom. Report coefficients
    # for triangles (free fourth atom), pendants, 5, 6 and 4-cycles.
    for inv in (False,True):
        base=support(5,inv)
        tag=(0,1,2 if inv else 0)
        counts=Counter()
        for h in V:
            for others in product(base,repeat=3):
                seq=list(others)
                seq.insert(h,tag)
                m=fail(seq)
                k=sum(t[0]<3 for t in others)
                counts[k,0]+=sum(m&t==t for t in TRI)
                counts[k,1]+=sum(m&t==t for t in range(64) if pc(t)==4 and t not in CYC)
                counts[k,2]+=comb(pc(m),5)
                counts[k,3]+=int(m==63)
                counts[k,4]+=sum(m&t==t for t in CYC)
        assert [[counts[k,j] for j in range(5)] for k in V]==[
            [0]*5,[0]*5,[6,0,0,0,0],[9,9,1,0,5]]

def graphs():
    # Map leaf positions to projections (face coordinates start at one).
    faces=list(combinations(V,3))
    projection=[tuple(next(k for k,f in enumerate(faces,1) if a not in f)
                      for a in (j,i)) for i,j in EDGES]
    assert projection==[(3,4),(2,4),(1,4),(2,3),(1,3),(1,2)]
    trees=[m for m in range(64) if pc(m)==3 and forest(m)]
    paths=[m for m in trees if any(m&c==m for c in CYC)]
    assert len(trees)==16 and len(paths)==12 and len(set(CYC))==3
    deleted=[next(m for m in paths if m&c==m) for c in CYC]
    assert len(set(deleted))==3
    for m,(rho,f) in enumerate(SCORE):
        tri=sum(m&t==t for t in TRI)
        pendants=sum(m&t==t for t in range(64) if pc(t)==4 and t not in CYC)
        five,six=comb(pc(m),5),int(m==63)
        assert rho==(m==0) and rho==f-tri+pendants-five+six and five>=6*six
        assert f<=1-pc(m)+comb(pc(m),2)-sum(m&t==t for t in trees if t not in deleted)
    for t in TRI:
        assert sum(pc(m)==4 and m&t==t for m in range(64))==3
    # Ordered marginal types in the six singles, then the Hessian quadratic.
    assert [(j-1,i) for i,j in EDGES]==[(0,0),(1,0),(2,0),(1,1),(2,1),(2,2)]
    for d in product(range(3),repeat=3):
        assert 2*sum(d[j-1]*d[i] for i,j in EDGES)==sum(t*t for t in d)+sum(d)**2
    pair_terms=Counter()
    for (e,f),roots in product(combinations(EDGES,2),EDGES):
        degree=[(i in e)+(i in f) for i in roots]
        if not set(e)&set(f):
            kind='one edge' if roots in (e,f) else 'split'
        elif 0 in degree:
            kind='isolated'
        elif 2 in degree:
            kind='center-leaf'
        else:
            kind='leaves'
        pair_terms[kind]+=1
    assert pair_terms=={'one edge':6,'split':12,'isolated':36,'center-leaf':24,'leaves':12}
    # For the Taylor estimate, any two roots in a tree or cycle admit
    # a two-edge extension exposing one new vertex at a time.
    for m,roots in product(trees+CYC,EDGES):
        known=set(roots)
        for _ in range(2):
            e=next(e for j,e in enumerate(EDGES) if m>>j&1 and len(set(e)-known)==1)
            known.update(e)
        assert len(known)==4
    assert 48*2+96*2+96*2==480
    q=F(1,1400)
    assert 1-(5+F(5,2)*480)*q-13*(6+26*480)*q*q>0 and 1-72*q>0
    assert (15+16+3)*6==204 and (204*10,204*32)==(2040,6528)

def transpose(word):
    return word[::-1].swapcase()

def trace(word):
    # Capital letters are ordinary factors; lower case means transpose.
    return min(w[k:]+w[:k] for w in (word,transpose(word)) for k in range(len(w)))

def formal_products():
    factors=[('PQ','RR'),('PR','RQ'),('PQ','QP')]
    words=[transpose(u)+v for u,v in factors]
    for order,w in zip(['1234','1243','1324'],words):
        word=''
        for j,h in enumerate(order):
            neighbors=sorted(set(order)-{h})
            a,b=[neighbors.index(order[k%4]) for k in [j-1,j+1]]
            k={(0,1):'P',(1,2):'Q',(0,2):'R'}[tuple(sorted([a,b]))]
            word+=k if a<b else k.lower()
        assert trace(word)==trace(w)
        assert 'p' in w.lower() and 'q' in w.lower()
        # Reversing the coupling swaps P and Q with transposes.
        assert trace(''.join(dict(P='q',p='Q',Q='p',q='P',R='r',r='R')[a] for a in w))==trace(w)
    # R=pX, p^T p=I. Right hand side is <X^T,pXb^T> + <X,pXb^T>.
    for w,v in zip(words,['XPXq','xPXq']):
        z=w.replace('R','PX').replace('r','xp').replace('pP','')
        assert trace(z)==trace(v)
    # Independent occurrence weights in L3, and the two cases of the slack.
    for x,y in product(range(5),repeat=2):
        a=(1-x)*(1-y)
        wt=[a,x*(1-y),(1-x)*y,x*y]
        assert sum(wt[1:])==1-a
        assert sum(u*v for i,u in enumerate(wt) for j,v in enumerate(wt) if i+j)==1-a*a
        for d in [3,4-2*x]:
            assert 1-a*a+2*(1-a)+a*d==3+a*(d-2-a)
        assert 2-2*x-a==(1-x)*(1+y)
        # Normalized residual diagonal (e=x/2-y), and impurity slack.
        e=F(x,2)-y
        assert 1-e-(1-x)==F(x,2)+y
        assert 2*e*(F(x,2)-e)+e**2==x*e-e*e
        # One fixed point of diagonal value e: transposed rows
        # lose twice the incoming mass 1-e in addition to the fixed row.
        assert 2*(1-e)+2*(1-e)==4-2*x+4*y
    # Saturation at the mixed block. For two stochastic rows u,v,
    # 1 - ||(u+v)/2||^2*2 = sum_i (u+v)_i (1-(u+v)_i)/2.
    for a,b in product(range(3),repeat=2):
        assert (a+b)**2+(a-b)**2==2*(a*a+b*b)
        assert (a+b)-(a+b)**2==(a+b)*(1-a-b)
    assert (1-F(1,2))**2+F(1,2)**2==F(1,2)

def tr(A):
    return list(zip(*A))

def mul(A,B):
    return [[sum(u*v for u,v in zip(x,y)) for y in tr(B)] for x in A]

def dot(A,B):
    return sum(u*v for x,y in zip(A,B) for u,v in zip(x,y))

def pm(p):
    return [[int(a==b) for b in range(len(p))] for a in p]

def compose(p,b):
    return tuple(b[i] for i in p)

def losses(P,Q,R):
    return [len(P)-dot(mul(A,B),mul(C,D)) for A,B,C,D in
            [(P,Q,R,R),(P,R,R,Q),(P,Q,Q,P)]]

def closest(A):
    n=len(A)
    val,p=max((sum(A[i][a] for i,a in enumerate(p)),p) for p in permutations(range(n)))
    x=n-val
    e=[1-A[i][a] for i,a in enumerate(p)]
    assert max(e)<=x/2 and min(e)>=0
    u=n-dot(A,A)
    slack=sum(t*(x-2*t)+t*t-sum(A[i][j]**2 for j in range(n) if j!=p[i])
              for i,t in enumerate(e))
    assert u>=x and u-2*x+x*x==slack>=0
    B=pm(p)
    if 0<x<1:
        U=[[v+(a-v)/x for a,v in zip(row,s)] for row,s in zip(A,B)]
        assert min(min(row) for row in U)>=0
        assert all(sum(row)==1 for row in U+tr(U))
        assert all(row[j]==max(row)>=F(1,2) for row,j in zip(U,p))
        assert dot(U,B)==n-1
        return B,x,U
    return B,x,None

def mixtures():
    from random import Random
    rng=Random(24371)
    for n in (3,5,7):
        I=tuple(range(n))
        ds=[p for p in permutations(I) if all(i!=j for i,j in enumerate(p))]
        der=pm(ds[0])
        assert losses(der,der,der)==[0,0,0] # not compatible
        for i in range(7):
            choices=[(rng.choice(ds),rng.choice(ds)) for _ in range(3)]
            weights=[F(1)-2*F(1,25+i),F(1,25+i),F(1,25+i)] if i<5 else [F(1,3)]*3
            parts=[(p,b,compose(p,b)) for p,b in choices]
            P,Q,R=[[[sum(w for w,f in zip(weights,perms) if f[j]==k)
                    for k in I] for j in I] for perms in zip(*parts)]
            # Ensure even integer zeros participate in Fraction divisions.
            P,Q,R=[[[F(t) for t in row] for row in A] for A in [P,Q,R]]
            p,x,U=closest(P)
            b,y,W=closest(Q)
            L=losses(P,Q,R)
            assert sum(L)>=3 and min(L)>=max(x,y)
            assert L==losses(tr(Q),tr(P),tr(R))
            assert L[2]>=max(n-dot(M,M) for M in (P,Q))
            X=mul(tr(p),R)
            D=sum(losses(p,b,R)[:2])
            Y=mul(mul(p,X),tr(b))
            assert D==2*n-dot(X,Y)-dot(tr(X),Y)
            assert max(X[j][j] for j in I)<=x/2
            assert D>=min(3,4-2*x)
            if max(x,y)<1:
                a=(1-x)*(1-y)
                assert L[2]>=1-a*a and sum(L[:2])>=2*(1-a)+a*D
                f=[(s,t) for s,t in product([p,U],[b,W]) if s and t]
                for j,(s,t) in enumerate(f):
                    if j:
                        assert min(losses(s,t,R)[:2])>=1
                    for k,(z,v) in enumerate(f):
                        if j+k:
                            assert dot(mul(s,t),mul(v,z))<=n-1
    S=pm([1,2,3,4,0])
    U=[[F(a+b,2) for a,b in zip(x,y)] for x,y in zip(S,tr(S))]
    assert losses(U,U,pm(range(5)))==[F(5,2),F(5,2),F(25,8)]
    assert all(max(row)==F(1,2) for row in mul(U,U))
    # Backtracking C=A has no triangle. Independent steps give the same
    # P,Q but a mixed triangle on positions 1,2,4.
    steps=[(i,j) for i,j in product(range(5),repeat=2) if U[i][j]]
    back=[(i,j,i) for i,j in steps]
    ind=[(i,j,k) for i,j in steps for k in range(5) if U[j][k]]
    for tri in combinations(V,3):
        mask=sum(1<<EDGES.index(e) for e in combinations(tri,2))
        for w in product(back,repeat=3):
            seq=[None]*4
            for h,t in zip(tri,w):
                seq[h]=t
            assert fail(seq)&mask!=mask
    assert any(a[0]==b[0] and a[2]==d[0] and b[2]==d[1]
               for a,b,d in product(ind,repeat=3))

def permutation_checks():
    for n in (3,5):
        I=tuple(range(n))
        ds=[p for p in permutations(I) if all(i!=j for i,j in enumerate(p))]
        dist=lambda a,b:sum(u!=v for u,v in zip(a,b))
        for p,b in product(ds,repeat=2):
            c=compose(p,b)
            d=[dist(c,I),dist(p,b),dist(c,compose(b,p))]
            assert losses(pm(p),pm(b),pm(c))==d
            assert sum(d)>=3
            assert (sum(d)==3)==((p==b or c==I) and dist(compose(p,p),I)==3)
    # Boundary P0 with two averaged rows. Test all b at n=5,7,
    # including permutations with fixed points. R=P0 b is forced.
    for n in (5,7):
        p=tuple((i+2)%n for i in range(n))
        H=pm(range(n))
        for i,j in product(range(2),repeat=2):
            H[i][j]=F(1,2)
        P=mul(H,pm(p))
        assert dot(P,P)==n-1
        hits=0
        twice=[[int(2*a) for a in row] for row in P]
        for b in permutations(range(n)):
            # Twice P0 b and twice b P0, by direct row/column permutations.
            inv=[b.index(i) for i in range(n)]
            R2=[[row[j] for j in inv] for row in twice]
            if dot(R2,[twice[j] for j in b])==4*(n-1):
                assert set(b[:2])=={0,1} and set(b[2:4])=={2,3}
                assert dot(R2,mul(R2,R2))<=8*(n-2)
                hits+=1
        assert hits>0

def main():
    if not __debug__:
        raise SystemExit('Run without -O: assertions are required.')
    graphs()
    formal_products()
    mixtures()
    permutation_checks()
    print('Projection, IE, trace words, rounding, coupled mixtures and boundary checks passed')
    root_identities()
    gap_table()
    perturbation()
    finite_gradients()
    print('Stationarity, irrationality identities, cycle scores, gap table and perturbation passed')

if __name__=='__main__':
    main()
