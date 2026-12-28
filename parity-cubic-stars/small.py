"""Exact Hall relaxation for a shared partition."""
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import prod, comb

def shared(r):
    colors=tuple(range(r))
    p=list(permutations(colors))
    words=list(product(colors,repeat=4))
    path=[(a,b,c,d) for a,b,c,d in words if a!=b and b!=c and c!=d]
    keys=list(combinations_with_replacement(colors,4))
    mult=Counter(tuple(sorted(w)) for w in words)
    simplex=tuple(tuple(int(i==j) for j in colors) for i in colors)
    pairs=list(combinations(colors,2))
    target=F(54,343) if r==3 else F(15,64)
    u,v=target.numerator,target.denominator
    seen=set()
    depths=Counter()
    @lru_cache(None)
    def split(i,j):
        rows=[]
        for w in keys:
            n=w.count(i)
            keep=tuple(a for a in w if a!=i)
            rows.append([(tuple(sorted(keep+(i,)*(n-k)+(j,)*k)),comb(n,k)*2**(4-n)) for k in range(n+1)])
        return rows
    def check(gap,pts,depth):
        if min(gap.values())>=0:
            depths[depth]+=1
            return
        assert depth<28,(r,pts,form)
        i,j=max(pairs,key=lambda e:sum((a-b)**2 for a,b in zip(pts[e[0]],pts[e[1]])))
        for s,t in ((i,j),(j,i)):
            new=tuple(tuple(a+b for a,b in zip(pts[i],pts[j])) if k==s else tuple(2*a for a in w) for k,w in enumerate(pts))
            c={w:sum(gap[a]*b for a,b in row) for w,row in zip(keys,split(s,t))}
            check(c,new,depth+1)
    orbits=equal=0
    for a,b,c in product(p,repeat=3):
        form=tuple(sorted(tuple(sorted(w)) for w in path if w[2]!=a[w[0]] and w[3]!=b[w[1]] and w[3]!=c[w[0]]))
        if form in seen:continue
        orbits+=1
        for perm in p:
            seen.add(tuple(sorted(tuple(sorted(perm[x] for x in w)) for w in form)))
        cnt=Counter(form)
        gap={w:24*u-(24//mult[w])*v*cnt[w] for w in keys}
        if (r==3 and len(form)==10 and any(sum(prod(x[i] for i in w) for w in form)==378 for x in set(permutations((3,3,1))))) or (r==4 and len(form)==60):
            equal+=1
            p0=(1,)*r if r==4 else next(x for x in set(permutations((3,3,1))) if sum(prod(x[i] for i in w) for w in form)==378)
            for i in colors:
                new=tuple(p0 if k==i else tuple(sum(p0)*a for a in w) for k,w in enumerate(simplex))
                sub={}
                for w in keys:
                    k=w.count(i)
                    z=tuple(x for x in w if x!=i)
                    sub[w]=sum(p0)**(4-k)*sum(prod(p0[x] for x in t)*gap[tuple(sorted(z+t))] for t in product(colors,repeat=k))
                check(sub,new,1)
        else:
            check(gap,simplex,0)
    assert (orbits,equal,max(depths))=={3:(22,1,5),4:(364,1,7)}[r]
    assert len(seen)=={3:74,4:6503}[r]
    involution=[1,0,2] if r==3 else [1,0,3,2]
    masses=[3,3,1] if r==3 else [1]*4
    good=[w for w in path if w[2]!=involution[w[0]] and w[3]!=involution[w[1]] and w[3]!=w[0]]
    assert all(len({w[i:i+2] for w in good})==r*(r-1) for i in range(3))
    assert F(sum(prod(masses[i] for i in w) for w in good),sum(masses)**4)==target
    print('r=%d: %d triples, %d quartics, %d orbits, depth %d, optimum %s' % (r,len(p)**3,len(seen),orbits,max(depths),target))
