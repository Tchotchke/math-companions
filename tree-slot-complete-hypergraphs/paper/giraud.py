"""Giraud identities, the affine-7 Pareto example, and an affine six-set witness."""
from fractions import Fraction as F
from itertools import combinations as choose, combinations_with_replacement as multisets, product
from math import comb, prod, isqrt
from collections import Counter

if not __debug__:
    raise RuntimeError('Assertions required')

# a,b,c,d, bias in billionths, and two prime orders. c=0 denotes complete B.
DATA = [
 (31704218,34184641,0,72875271,0,113,0),
 (30822885,40740231,0,70365565,0,11,0),
 (27552653,41211623,0,71984709,0,7,0),
 (26416113,33695496,0,71268224,0,11,0),
 (22954430,30305987,24369883,40192769,66622963,7,5),
 (13626802,14253159,33212217,38108870,8978235,331,31),
 (14558634,15187393,34058988,40432605,7112685,359,23),
 (18976308,21239171,37847525,47853630,20651724,47,13)]
T = ['4567 1256 2345','4567 0356 2345','4567 0356 1346','4567 1256 0145',
     '0356 1256 1357','1346 0246 2367','2345 0145 1357','0356 1256 2345']
T = [[frozenset(map(int,t)) for t in row.split()] for row in T]
I = range(8)
W = [sum(row[:4]) for row in DATA]
PLANES = [frozenset(q) for q in choose(I,4) if q[0]^q[1]^q[2]==q[3]]
REFERENCE = F(1539713439768999586977436152752844095007641,10000040000060000040000010000000000000000000)

def partitions(x,labels=()):
    # Equality types of ordered samples of x points.
    if len(labels)==x:
        yield labels
    else:
        for v in range(max(labels,default=-1)+2):
            yield from partitions(x,labels+(v,))

def mark_patterns(x):
    for labels in partitions(x):
        r=len(set(labels))
        triples=list(choose(range(r),3))
        for vector in product((0,1),repeat=len(triples)):
            lines={t for t,m in zip(triples,vector) if m}
            # Two collinear triples sharing two distinct labels force all
            # four triples collinear, by uniqueness of the line.
            if any(sum(t in lines for t in choose(q,3)) in (2,3) for q in choose(range(r),4)):
                continue
            marks={t for t in choose(range(x),3)
                   if tuple(sorted(labels[i] for i in t)) in lines}
            yield r,len(lines),marks

def pattern_weight(s,x,r,l):
    # Number of injective assignments to a fixed ordered list of r distinct
    # labels with the specified collinearity type, for x <= 4.
    if not s:return int(r==x and l==0)   # no-mark control
    assert x<=4 and s>=3 and all(s%p for p in range(2,isqrt(s)+1))
    N=s*s
    total=prod(N-j for j in range(r))
    if r==3:
        h=N*(N-1)*(s-2)
        total=[total-h,h][l]
    if r==4:
        one=N*(N-1)*(s-2)*(N-s)
        four=N*(N-1)*(s-2)*(s-3)
        total={0:total-4*one-four,1:one,4:four}[l]
    assert total>=0
    return F(total,N**x)

def inner(n,x):
    keys=list(product(range(x),range(x,n)))
    for r,l,H in mark_patterns(x):
        for bits in product((0,1),repeat=len(keys)):
            M=dict(zip(keys,bits))
            def covered(q):
                a=[i for i in q if i<x]
                b=[j for j in q if j>=x]
                if len(a)==4:return sum(t in H for t in choose(q,3)) in (0,4)
                if len(a)==3:return tuple(a) in H
                if len(a)==2:return sum(M[e] for e in product(a,b))%2==0
                return not a
            def expensive(t):
                a=[i for i in t if i<x]
                b=[j for j in t if j>=x]
                if len(a)==3:return t not in H
                return len(a)==1 and M[a[0],b[0]]==M[a[0],b[1]]
            hit=any(covered(q) for q in choose(range(n),4))
            colors=frozenset(int(expensive(t)) for t in choose(range(n),3))
            yield hit,colors,len(keys),r,l

def inner_check():
    hist=Counter()
    for n in (3,4,5):
        for x in range(n+1):
            for hit,colors,k,r,l in inner(n,x):
                if n==3: assert len(colors)==1
                if n==4 and not hit: assert colors=={0,1}
                if n==5: assert hit
                hist[n,x,hit,colors,k,r,l]+=1
    return hist

def inner_price(hist,a,b,s):
    ans={3:F(),4:F()}
    prob=Counter()
    for (n,x,hit,colors,k,r,l),cnt in hist.items():
        if n==5:continue
        w=F(cnt,2**k)*pattern_weight(s,x,r,l)
        prob[n,x]+=w
        if (hit if n==4 else 1 in colors):
            ans[n]+=comb(n,x)*a**x*b**(n-x)*w
    assert all(p==1 for p in prob.values()) and len(prob)==9
    h=F((s*s-1)*(s-2),s**4) if s else F()
    j=F(2*s-3,2*s*s) if s else F()
    assert ans[3]==a**3*(1-h)+F(3,2)*a*b*b
    assert ans[4]==a**4+b**4+3*a*a*b*b+4*h*a**3*(b-a*(1-j))
    return ans[4],ans[3]

def cross(flags,tags,bits,full):
    # AA B has color 0. A BB uses 0 on unequal bits, 1 or 2 on equal.
    A,B=range(len(flags)),range(len(tags))
    colors=set()
    if len(A)>=2 and len(B):colors.add(0)
    for j,k in choose(B,2):
        seen=set()
        for i in A:
            col=0
            u=bits[i*len(B)+j]
            if u==bits[i*len(B)+k]:
                switch=flags[i] if full else (u==0 and tags[j]!=tags[k])
                col=1+int(switch)
            # AABB is covered exactly if the two ABB colors coincide.
            if col in seen:return True,frozenset()
            seen.add(col)
        colors.update(seen)
    return False,frozenset(colors)

def pure_states(n,base,complete):
    # Superset of all realizable sets of colors on uncovered samples.
    if n<=2:return [set()]
    if n==3:return [{base}] if complete else [{base},{2}]
    if n==4 and not complete:return [{base,2}]
    return []

def cross_check():
    hist=Counter()
    counts=[0,0]
    for full in (False,True):
        for n in (3,4,5,6):
            for x in range(1,n):
                y=n-x
                pure=[a|b for a,b in product(pure_states(x,1,False),pure_states(y,0,full))]
                if not pure: continue  # already contains an inner edge
                for flags in multisets((0,1) if full else (0,),x):
                    for tags in multisets((0,) if full else (0,1),y):
                        for bits in product((0,1),repeat=x*y):
                            counts[full]+=1
                            hit,colors=cross(flags,tags,bits,full)
                            if n<=4:hist[full,flags,tags,sum(bits),hit,colors]+=1
                            if not hit:
                                for s in pure:
                                    assert len(s|colors)>=n-2,(flags,tags,bits,s,n)
    print('Cross configurations (split B, complete B)',counts)
    return hist

def mixed_price(hist,A,B,s,z,full):
    assert 0<=s<=1 and 0<=z<=1
    cover=F()
    triple=[F(),F(),F()]
    for (f,flags,tags,ones,hit,cols),cnt in hist.items():
        if f!=full:continue
        x,y=len(flags),len(tags)
        val=cnt*z**(x*y-ones)*(1-z)**ones*comb(x+y,x)*A**x*B**y
        if full:val*=comb(x,sum(flags))*s**sum(flags)*(1-s)**flags.count(0)
        else:val*=F(comb(y,sum(tags)),2**y)
        if x+y==3:
            assert not hit and len(cols)==1
            triple[next(iter(cols))]+=val
        elif hit:cover+=val
    if full:
        assert z==F(1,2)
        assert cover==3*A*A*B*B*(1-s*(1-s))
        assert triple[2]==F(3,2)*A*B*B*s
    else:
        assert cover==3*A*A*B*B*(1+(1-2*z)**4-2*z*z*(1-z)**2)
        assert triple[2]==F(3,2)*A*B*B*z*z
    assert triple[1]+triple[2]==3*A*B*B*(z*z+(1-z)**2)
    assert sum(triple)==3*A*B*(A+B)
    return cover,triple

def check_outer():
    assert len(PLANES)==14
    for i,row in enumerate(T):
        assert all(e in PLANES and i not in e for e in row)
        assert all(len(e|f)==6 for e,f in choose(row,2))
        assert set.union(set(),*row)==set(I)-{i}
    counts=Counter()
    for s in multisets(I,6):
        cnt=Counter(s)
        if any(e<=cnt.keys() for e in PLANES):counts['plane']+=1
        elif sum(c>=2 for c in cnt.values())>=2:counts['22']+=1
        else:
            i=max(cnt,key=cnt.get)
            n=cnt[i]
            assert n>=3,s
            if n<6:
                for targets in choose(T[i],n-2):
                    assert set.union(set(),*targets).intersection(s),(s,targets)
            counts[n]+=1
    assert sum(counts.values())==1716
    print('Six-multisets',dict(counts))

def score(hist,mixed,marks=True):
    total=24*sum(prod(W[j] for j in e) for e in PLANES)
    total+=6*sum(a*a*b*b for a,b in choose(W,2))
    for i,(a,b,c,d,bias,m,o) in enumerate(DATA):
        A,B=a+b,c+d
        C,D,E=costs=[sum(W[j] for j in t) for t in T[i]]
        assert C<=D<=E
        s=max(F(),F(1,2)-F(E-D,A))
        fa,ra=inner_price(hist,a,b,m if marks else 0)
        fb,rb=inner_price(hist,c,d,o if marks else 0)
        g,t=mixed_price(mixed,A,B,s,F(1,2)-F(bias,10**9),not c)
        t[0]+=B**3-rb
        t[1]+=A**3-ra
        t[2]+=ra+rb
        assert sum(t)==W[i]**3
        price=fa+fb+g+4*sum(v*w for v,w in zip(t,costs))
        if marks:
            assert t[0]>=t[1]>=t[2]
            assert price<W[i]**4+4*C*W[i]**3
        total+=price
    return total/sum(W)**4

def pareto(hist):
    f,r=inner_price(hist,2,3,7)
    f/=5**4
    r/=5**3
    p=F(19,50)
    q=1-p
    assert f<p**4+q**4+3*p*p*q*q
    assert r<p**3+F(3,2)*p*q*q
    assert (f, r) == (F(4915769, 14706125), F(16423, 60025))
    print('Non-Giraud Pareto example',f,r)
    return f, r

def sharp_certificate():
    # Check the pointwise inequalities used before averaging.
    for x,u,v,w in product((0,1),repeat=4):
        k=u+v+w
        if x+k:
            assert 3+2*comb(k,2)<=3*(x+k)
        if 1<=x+k<=3:
            assert (1-x-u)*(1-v-w)<=0
            assert sum((1-2*i)*(1-2*j) for i in (x,u) for j in (v,w))==4*(1-x-u)*(1-v-w)
    # Polynomial identity tests by interpolation. Individual degrees <= 2,2,3.
    for d,e,t in product(map(F,range(3)),map(F,range(3)),map(F,range(4))):
        s=1+t
        L=s*s*(2-t)/2
        assert 2-L==(t-1)**2*(t+2)/2
        K=(1-2*d)*(1-2*e)
        left=1+2*d*d+3*t*d+s**3*(1+2*e*e)-3*t*s*s*e+L*K-1-3*s*s/2
        assert left==2*(d+e-F(1,2))**2+2*(s**3-1)*(e-F(1,2))**2+d*((1-e)*t**3+e*t*(6-t*t))
        assert 1+2*e*e-2*e==F(1,2)+2*(e-F(1,2))**2
    print('Sharpness local inequalities and interpolation PASS')

def side_tests():
    # The three lightest individual legal destinations, at our weights.
    # A single target may omit any O whose triples together with i span a plane.
    for i in I:
        J=set(I)-{i}
        allowed=[J-set(o) for k in range(8) for o in choose(sorted(J),k)
                 if all(frozenset((*q,i)) in PLANES for q in choose(o,3))]
        cost=lambda e:sum(W[v] for v in e)
        assert len(allowed)==36
        assert list(map(cost,T[i]))==sorted(map(cost,allowed))[:3]
        assert len(set(T[i]))==3
    # Lower bound on repairs of ONE deleted plane using full 1111/211 rules.
    # Units 12 / sum(W)^4. Scale by 4 to assign costs to its four five-sets.
    ratios=[]
    for P in PLANES:
        spent=0
        for v in set(I)-P:
            q=sorted(P|{v})
            assert [e for e in PLANES if e.issubset(q)]==[P]
            new4=min(8*prod(W[i] for i in e) for e in choose(q,4) if v in e)
            repairs=sum(min(W[i]**2*W[j]*W[k]*(4 if v in (i,j,k) else 1)
                            for j,k in choose([z for z in q if z!=i],2)) for i in q)
            spent+=min(new4,repairs)
        ratios.append(F(spent,8*prod(W[i] for i in P)))
    assert min(ratios)>3
    print('Three lightest destinations PASS, minimum repair ratio bound',min(ratios))

def main():
    sharp_certificate()
    side_tests()
    h=inner_check()
    print('Inner configurations',sum(h.values()))
    example = pareto(h)
    j=cross_check()
    check_outer()
    val=score(h,j)
    no_marks=score(h,j,False)
    assert sum(W)==10**9
    assert val<no_marks
    assert F(153899878205,10**12)<val<F(153899878206,10**12)<REFERENCE
    assert REFERENCE-val>F(70849887,10**12)
    print('Total input weight',sum(W))
    print('t(6,4) <=',val)
    print('Ceiling in trillionths',-(-val.numerator*10**12//val.denominator))
    print('Saving vs reference',REFERENCE-val)
    print('Without marks (fixed weights)',no_marks)
    return example, val

if __name__=='__main__':main()
