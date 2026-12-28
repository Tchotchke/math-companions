"""Exact upper screen for antichain slots on q equal subtrees. No data or solvers."""
from itertools import combinations as C
from functools import lru_cache
if not __debug__: raise RuntimeError

def colors(q):
    # A child pair contributes a color (slot). To charge h-1 units when h
    # children are occupied, a monochromatic triangle is impossible, and
    # any four children displaying <=2 colors require a transversal.
    pairs=[(i,j) for j in range(q) for i in range(j)]
    limit=q*q//4   # any one color is triangle free
    grid=[[-1]*q for _ in range(q)]
    counts=[]
    best=[0,()]
    # An upper bound on sum of squared loads fills the largest classes first.
    @lru_cache(None)
    def add(s,left):
        v=0
        for x in s:
            y=min(left,limit-x)
            v+=y*(2*x+y)
            left-=y
            if not left:break
        a,b=divmod(left,limit)
        return v+a*limit**2+b*b
    def rec(pos,value):
        if pos==len(pairs):
            if value>best[0]: best[:]=value,tuple(grid[i][j] for i,j in pairs)
            return
        if value+add(tuple(sorted(counts,reverse=True)),len(pairs)-pos)<=best[0]:return
        i,j=pairs[pos]
        for c in range(len(counts)+1):
            if any(grid[h][i]==grid[h][j]==c for h in range(i)):continue
            new=c==len(counts)
            if new:counts.append(0)
            grid[i][j]=c
            score=value+2*counts[c]+1
            for h,k in C(range(i),2):
                if len({grid[h][k],grid[h][i],grid[h][j],grid[k][i],grid[k][j],c})<=2:
                    score-=2
            counts[c]+=1
            rec(pos+1,score)
            counts[c]-=1
            if new:counts.pop()
    rec(0,0)
    assert 14*best[0]<=q**4-q
    return best

def borrow():
    # An extra activation must exclude every independent 4-support of this seed.
    supports=[s for s in C(range(8),4) if s[0]^s[1]^s[2]^s[3]]
    mask={p:sum(1<<i for i,s in enumerate(supports) if set(p)<=set(s)) for p in C(range(8),2)}
    @lru_cache(None)
    def feasible(m,k):
        if not m:return ()
        if not k or bin(m).count('1')>12*k:return None
        for p in C(supports[(m&-m).bit_length()-1],2):
            t=feasible(m&~mask[p],k-1)
            if t is not None:return (p,)+t
    assert max(bin(v).count('1') for v in mask.values())==12
    a=2**len(supports)-1
    assert feasible(a,6) is None
    witness=feasible(a,7)
    assert witness and len(witness)==7
    print('minimum pair blocker',witness)

def pentagon():
    # Degree <=4 in each variable. Equality on a five-point grid proves identity.
    from itertools import product
    for a,b,c,d,e in product(range(5),repeat=5):
        r=a*b+b*c+c*d+d*e+e*a
        s=a*c+a*d+b*d+b*e+c*e
        delta=a*d+c*e-d*e
        old=r*r+s*s-2*(a*b*c*d+a*b*c*e+a*b*d*e+a*c*d*e+b*c*d*e)
        new=((a+c)*(b+d+e))**2+(a*c+b*(d+e))**2+(d*e)**2-2*a*b*c*(d+e)
        assert new-old==2*delta*(r-s+delta)+2*b*d*e*(a+c-d-e)

def main():
    pentagon()
    borrow()
    scores = []
    for q in range(2, 7):
        score, pattern = colors(q)
        print('q, relaxed score and colors', q, score, pattern)
        scores.append(score)
    assert scores == [1, 5, 18, 42, 91]
    return scores


if __name__ == '__main__':
    main()
