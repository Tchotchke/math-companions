#!/usr/bin/env python3
"""Four-group rotations for eight and a depth-sensitive circular construction."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations as C, combinations_with_replacement as R, permutations, product
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

D = range(4)
ALL = frozenset(D)
REFERENCE = F(3543,40960)
SEC9 = F(765046,10**6)

def show(name, q):
    i,r = divmod(q.numerator, q.denominator)
    print(f'{name} = {q}  ({i}.{10**14*r//q.denominator:014d} truncated)')

# ---- k = 8. Three pair colors and four groups. ----
HIGH = (0,0,1,2)
REP = (1,2,2,1)
W = (236525,236525,263475,263475)
P = (327981,327981,348660,348660)

def destinations(i):
    return tuple(j for j in D if REP[i]!=REP[j])

def color(i,a,b):
    if a==b:
        return REP[i]
    return HIGH[i] if a//2!=b//2 else 3-HIGH[i]-REP[i]

def bit_certificate():
    # Within a cell, return exact conditional probabilities of an expensive
    # triple and of a covered quartet for every number of A vertices.
    counts={}
    for n in (3,4,5):
        for k in range(n+1):
            slots=list(product(range(k),range(k,n)))
            hits=0
            for assignment in product(range(2),repeat=len(slots)):
                bits=dict(zip(slots,assignment))
                def expensive(t):
                    a=[v for v in t if v<k]
                    if len(a)!=1:
                        return len(a)==3
                    return len({bits[a[0],v] for v in t if v>=k})==1
                def hit(q):
                    a=[v for v in q if v<k]
                    if len(a)!=2:
                        return len(a) in (0,4)
                    return sum(bits[v,w] for v in a for w in q if w>=k)%2==0
                if n==3:
                    hits+=expensive(range(3))
                if n==4:
                    hits+=hit(D)
                    if not hit(D):
                        assert {expensive(t) for t in C(D,3)}=={False,True}
                if n==5:
                    assert any(hit(q) for q in C(range(5),4))
            counts[n,k]=F(hits,2**len(slots))
    def law(p):
        r,f=(sum(comb(n,k)*p**k*(1-p)**(n-k)*counts[n,k]
                 for k in range(n+1)) for n in [3,4])
        assert f==p**4+(1-p)**4+3*p*p*(1-p)**2
        assert r==p**3+F(3,2)*p*(1-p)**2
        return f,r
    return law

def group_states(i):
    # Occupied cells, including all multiplicities through four. Retain
    # both possible targets of any triple and allow every local four.
    states=set()
    for u in product(range(5),repeat=4):
        if all(u) or sum(x>=2 for x in u)>=2:
            continue
        seq=[j for j in D for _ in range(u[j])]
        cs=frozenset(color(i,a,b) for a,b in C(seq,2))
        for dest in C(destinations(i),max(0,max(u)-2)):
            assert sum(u)==int(bool(seq))+len(cs)+len(dest)
            states.add((sum(u),cs,frozenset(dest)))
    return states

def check8():
    # Check global capacity directly as well as the color/target accounting.
    states=list(map(group_states,D))
    freq=Counter()
    for s in product(*states):
        if any(s[i][1]&s[j][1] for i,j in C(D,2)):
            continue
        if any(s[j][0] for _,_,dest in s for j in dest):
            continue
        assert all(not (s[i][2]&s[j][2]) for i,j in C(D,2))
        freq[sum(t[0] for t in s)]+=1
    assert max(freq)==7
    print('k=8 reduced local states',list(map(len,states)), 'legal joint states',sum(freq.values()))
    return bit_certificate()

def score8(law, weights=W, splits=P, single=False):
    # Two independent counts, by ordered label tuples and by group totals.
    w=[F(x,sum(weights)) for x in weights]
    p=[F(x,10**6) for x in splits]
    assert min(w)>0 and all(0<=x<=1 for x in p)
    direct=closed=F(0)
    for i,x in enumerate(w):
        a,b=destinations(i)
        assert w[a]<=w[b]
        f,r=(1,0) if single else law(p[i])
        t=(1-r)*w[a]+r*w[b]
        internal=0
        for q in product(D,repeat=4):
            shape=sorted(Counter(q).values())
            if shape in ([1,1,1,1],[2,2]):
                internal+=1
            elif shape==[4]:
                internal+=f
        direct+=internal*(x/4)**4+sum(4*(x/4)**3*t for _ in D)
        closed+=(60+4*f)*(x/4)**4+x**3*t/4
        for j in range(i):
            hits=sum(color(i,a,b)==color(j,c,d) for a,b,c,d in product(D,repeat=4))
            direct+=6*hits*(x*w[j]/16)**2
            closed+=6*x*x*w[j]**2*F(5+int(HIGH[i]==HIGH[j]),16)
    assert direct==closed
    return direct

# ---- k = 3m+1. Four-digit circle. Positions numbered from zero. ----
@lru_cache(None)
def trie(n,root=True):
    """Keep first digits and suppress all later unary nodes."""
    if not root and n<=1:
        return (((),),) if n else ((),)
    result=[]
    for heads in R(D,n):
        if not root and heads[0]==heads[-1]:
            continue
        for subs in product(*(trie(heads.count(i),False) for i in D)):
            result.append(tuple((i,)+w for i in D for w in subs[i]))
    return tuple(result)

@lru_cache(None)
def key(x,y):
    return next((i,a^b) for i,(a,b) in enumerate(zip(x,y)) if a!=b)

def line(a,k):
    return frozenset((a,a^k[1]))

@lru_cache(None)
def dest(t):
    ps=[(key(x,y),x[0]) for x,y in C(t,2)]
    if min(ps)[0][0]==max(ps)[0][0]:
        return frozenset()
    k,a=max(ps)
    L=line(a,k)
    return L if all(x[0] in (a,a^k[1]) for x in t) else ALL-L

def protect(c):
    return {1:2,2:1,3:1}[c]

def covered(q, alignment=True):
    # For the compressed mixed checks, allow all deletions that would
    # require alignment. The five-word 3+2 case is handled separately.
    groups=[tuple(w for w in q if w[0]==i) for i in D]
    groups=sorted(filter(bool,groups),key=len,reverse=True)
    x=groups[0]
    a=x[0][0]
    if len(groups)==4:
        return True
    if len(groups)==3:
        return not any(w[0]==a^key(*x)[1] for w in q)
    if len(groups)==1:
        # Delete exactly a first split 3+1 with rainbow inner triple,
        # regardless of the absolute depths of the two splits.
        ps=[key(v,w) for v,w in C(x,2)]
        j,c=min(ps)
        return not (sum(d==j for d,_ in ps)==3
                    and len({d for d,_ in ps})==2)
    y=groups[1]
    h=a^y[0][0]
    if len(x)==2:
        k,l=key(*x),key(*y)
        c=k[1]
        if c!=l[1] or c==h or line(a,k)&line(a^h,l):
            return True
        if h==protect(c):
            return False
        return k!=l if alignment else False
    ks=[key(v,w) for v,w in C(x,2)]
    if min(ks)[0]==max(ks)[0]:
        return False
    c=max(ks)[1]
    if min(ks)[1]!=c:
        return h==c
    return h in (protect(c),c)

def check32():
    # For three in digit a and two in b, a fixed pair in b would
    # require the same color on every pair in a. If h isn't protected,
    # deletion would also require all depths equal, an impossibility.
    for a,b in C(D,2):
        for c in (1,2,3):
            if a^b in (c,protect(c)):
                continue
            for i,j,k in product(D,repeat=3):
                assert not (i^j==i^k==j^k==c)
    # Independent replay. A triple has at most two distinct split depths.
    # The opposite pair may coincide with either or with neither. Nothing
    # in the rules compares depths across branches except for equality.
    cases=0
    for a,b in permutations(D,2):
        for x in trie(3,False):
            t=tuple((a,)+w for w in x)
            assert {key(v,w)[0] for v,w in C(t,2)}<={1,2}
            for d,c in product((1,2,3),repeat=2):
                prefix=(b,)+(0,)*(d-1)
                five=t+(prefix+(0,),prefix+(c,))
                assert any(covered(q) for q in C(five,4)),five
                cases+=1
    print('3+2 depth cases',cases)

def check7():
    # The default predicate uses absolute depths, regardless of input order.
    for q,expected in [(((0,0),(0,1),(3,0,0),(3,0,1)),True),
                       (((0,0),(0,1),(3,0),(3,1)),False),
                       (((0,0),(0,1),(2,0,0),(2,0,1)),False)]:
        assert all(covered(z)==expected for z in permutations(q))
    for n in (2,3,4):
        count=0
        for w in trie(n):
            count+=1
            if n==4 and covered(w,alignment=False):
                continue
            links=frozenset().union(*(dest(t) for t in C(w,3)))
            colors={key(a,b)[1] for a,b in C(w,2)}
            for s in C(D,5-n):
                assert links.intersection(s) or any(i^j in colors for i,j in C(s,2)),(w,s)
        print('mixed five-sets, word count',n,'trie cases',count)
    check32()
    # 3+2 is the only five-word split permitting a quartet whose
    # acceptance needs actual alignment across root children.
    counts=Counter()
    for w in trie(5):
        shape=tuple(sorted(Counter(v[0] for v in w).values()))
        counts[shape]+=1
        if shape!=(2,3):
            assert any(covered(q,alignment=False) for q in C(w,4)),w
    print('five-word trie cases',sum(counts.values()))
    for b,g,c in product(D,range(5),D):
        if bool(b)==bool(g) and g+c<=4:
            assert b+g-int(bool(b))<=3+b-c

def score7():
    # All first-digit shapes. Conditional word-edge probabilities for
    # the three nontrivial repeated shapes are independently tallied.
    rainbow=F(24,64-4)
    # Rainbow yields zero hits. A nonrainbow inner triple has
    # two independent uniform colors and the fourth digit XOR is uniform.
    p31=F(0)
    for outer,inner,h in product((1,2,3),repeat=3):
        t=((0,0,0),(0,0,inner),(0,outer),(h,))
        if covered(t):
            p31+=(1-rainbow)/27
    assert p31==F(4,15)
    # Specified-color pair keys have probability 4^{-j} at depth j>=1.
    omit=F(0)
    for a,b in C(D,2):
        for c in (1,2,3):
            if a^b==c:
                continue
            omit+=F(1,9) if a^b==protect(c) else F(1,15)
    assert F(6,256)*omit==F(1,40)
    omit4=F(48,256-4)*rainbow
    assert omit4==F(8,105)
    inside=(24+144*F(1,3)+48*p31+36-6*omit+4*(1-omit4))/256
    assert inside==F(155,336)
    return (24+36+4*inside+4*4*2*(1-rainbow)+4*6*4)/256

def rounding_test():
    # If §9 was rounded up to the next millionth, Proposition 3.2
    # would need 24e+4c (a multiple of four) inside this interval.
    for n in range(6,27):
        lo=(SEC9-F(1,10**6))*24*n**4/343
        hi=SEC9*24*n**4/343
        for d in range(n+1):
            offset=n*(3*n-2)-F(11*d,16)
            assert (hi-offset)//4==(lo-offset)//4
    print('Proposition 3.2 ceiling-match exclusions: n=6,...,26')

def reconstruction():
    """Restrict Example 4.3 to two word labels in each of eight columns.
    Compare the circular and unrotated pair descriptions on every four-set."""
    seed=set()
    for e in C(range(16),4):
        pieces=[[v for v in e if v//8==i] for i in (0,1)]
        if not all(pieces):
            a,b,c,d=[v//2 for v in e]
            circular=(a^b^c^d)==0
        else:
            circular=False
            for source,target in (pieces,pieces[::-1]):
                if len(source)==2 and source[0]//2==source[1]//2:
                    circular=target[0]//2 ^ target[1]//2 == 1
        parts=[[v for v in e if v//4==i] for i in D]
        sizes=sorted(map(len,parts))
        unrotated=sizes==[0,0,0,4]
        if sizes==[0,0,2,2]:
            unrotated=len({i//2 ^ int(s[0]//2==s[1]//2)
                           for i,s in enumerate(parts) if s})==1
        assert unrotated==circular
        if circular:
            seed.add(e)
    assert len(seed)==108
    # Each deleted group costs a unit of capacity (check none, one, two).
    for r in range(3):
        for missing in C(D,r):
            other=[v for v in range(16) if v//4 not in missing]
            assert all(seed.intersection(C(s,4)) for s in C(other,7-r))
    # Balanced expansion with two whole target groups.
    reference=(24*len(seed)+6*comb(16,2)+16*(16+F(5,16)))/16**4
    assert reference==F(3573,65536)
    return reference

def main():
    law=check8()
    rounding_test()
    reference=reconstruction()
    rotated=score8(law,[1]*4,[500000]*4)
    assert reference-rotated==F(3,2048)
    show('unrotated expansion',reference)
    show('rotated expansion',rotated)
    simple=score8(law,[1]*4,single=True)
    assert simple==F(109,2048)
    fixed=score8(law,W,[500000]*4)
    best=score8(law)
    assert best<fixed<rotated<simple
    assert best==F(866014601152241569754251161986929971514561,
                   16384000000000000000000000000000000000000000)
    show('weighted with balanced cells',fixed)
    assert best<simple<F(53530915,10**9)<24*SEC9/343
    show('t8 simple',simple)
    show('t8 weighted',best)
    show('rescaled t8',best*343/24)
    show('saving from section 9 threshold',24*SEC9/343-best)
    check7()
    coeff=score7()
    assert coeff/8==F(74359,860160)<REFERENCE
    assert REFERENCE-coeff/8==F(11,215040)
    assert F(443,640)-coeff==F(13,21504)
    show('t(3m+1,4) coefficient',coeff)
    show('t7',coeff/8)
    show('saving vs reference',REFERENCE-coeff/8)
    return coeff/8, simple, best

if __name__=='__main__':
    main()
