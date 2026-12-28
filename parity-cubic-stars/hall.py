"""Exact padded-list tests with both directional and cross deletions."""
from fractions import Fraction as F
from itertools import permutations, combinations, product
from collections import defaultdict
from random import Random

def verify():
    rng=Random(23865)
    for it in range(36):
        r=4
        q=F(1,r)
        n=4+it%2
        C=range(n)
        w=[rng.randrange(1,20) for i in C]
        w=[F(a,sum(w)) for a in w]
        def avg(a):return sum(x*y for x,y in zip(w,a))
        pairs=list(combinations(range(3),2))
        labels=[rng.sample(list(range(r))+[rng.randrange(r)]*(n-r),n) for _ in range(3)]
        M={}
        for a,b in pairs+[(j,j) for j in range(3)]:
            M[a,b]=[[labels[a][i]==labels[b][j] or rng.randrange(20)<it%8 for j in C] for i in C]
        row=lambda A:[avg(v) for v in A]
        lists=[];x=[];total=0
        for a in range(3):
            U=M[a,a];V=list(zip(*U))
            p,t=row(U),row(V)
            x.append(list(map(min,p,t)))
            total+=2*avg(p)
            prob=defaultdict(int)
            for order in permutations(C):
                left=F(1);mass=F(1);seen=[];sel=[]
                for i in order:
                    mass*=w[i]/left
                    left-=w[i]
                    D=U if p[i]<=t[i] else V
                    if not any(D[i][j] for j in seen):
                        if D is U:sel.insert(0,i)
                        else:sel.append(i)
                    seen.append(i)
                assert len(sel)<=r and all(not U[i][j] for i,j in combinations(sel,2))
                prob[tuple(sorted(sel))+(-1,)*(r-len(sel))]+=mass
            assert sum(prob.values())==1
            for i in C:assert sum(p for L,p in prob.items() if i in L)==w[i]/x[a][i]
            lists.append(prob)
        V0=2*sum(avg([(u-q)**2 for u in X]) for X in x)
        A=sum(avg(X)-q for X in x)
        E0=A;J=slots=0
        for a,b in pairs:
            d=row(M[a,b]); e=row(zip(*M[a,b]))
            total+=2*avg(d)
            D=[0]*n;G=[0]*n
            for (L,p),(R,t) in product(lists[a].items(),lists[b].items()):
                T=next(P for P in permutations(R) if all(min(i,j)<0 or M[a,b][i][j] for i,j in zip(L,P)))
                for i,j in zip(L,T):
                    X=x[a][i] if i>=0 else 0
                    Y=x[b][j] if j>=0 else 0
                    if i>=0:D[i]+=p*t*X*Y/w[i]
                    if j>=0:G[j]+=p*t*X*Y/w[j]
                    J+=p*t*(X+Y-2*q)**2/2
                    slots+=p*t*(X+Y)*((X-q)**2+(Y-q)**2)
            assert avg(D)==avg(G) and all(D[i]<=d[i] and G[i]<=e[i] for i in C)
            E0+=avg(D)-q
            V0+=avg([(u-q)**2 for u in D])+avg([(u-q)**2 for u in G])
        E=total/2-6*q
        assert 0<=A<=2*E and 0<=E0==J<=E
        assert V0<=slots<=6*q*A+2*max(map(max,x))*E0
    print('exact clock and Hall expectations on 36 weighted digraphs OK')
if __name__=='__main__':verify()
