"""Exact maximization of the disjoint-pair error on a rational polytope."""
from fractions import Fraction as F
from itertools import combinations

def rows():
    # Each tuple (l,a,b,c,d) means l + (a,b,c,d) . (s,b,e,t) >= 0.
    yield from [(0,1,0,0,0),(0,0,1,0,0),(4,-1,0,0,0),(1,0,0,1,0),
                (4,0,-1,-1,0),(2,0,0,0,-1),(4,0,0,0,1),
                (0,1,1,2,-2),(0,1,0,2,0)]
    for k in (F(1,2),1,2,4):
        yield (0,k,F(2,k),0,-2)

def solve(mat):
    n=len(mat)
    a=[list(map(F,row)) for row in mat]
    for i in range(n):
        j=next((j for j in range(i,n) if a[j][i]),None)
        if j is None:return None
        a[i],a[j]=a[j],a[i]
        a[i]=[x/a[i][i] for x in a[i]]
        for j in range(n):
            if i!=j and a[j][i]:
                a[j]=[x-a[j][i]*y for x,y in zip(a[j],a[i])]
    return [v[-1] for v in a]

def verify(small=False):
    cons=list(rows())
    if small:cons.extend([(2,-1,0,0,0),(1,0,0,-1,0)])
    num,den=(7,1) if small else (44,5)
    def loss(s,b,e,t):
        return num*(s+b+e-t)-den*(s*s+4*b*e+t*t)
    H=[[-10,0,0,0],[0,0,-20,0],[0,-20,0,0],[0,0,0,-10]]
    H=[[v//5*den for v in row] for row in H]
    g=[num,num,num,-num]
    count=0
    for k in range(5):
        for eq in combinations(cons,k):
            a=[H[i]+[row[i+1] for row in eq]+[-g[i]] for i in range(4)]
            a+=[list(row[1:])+[0]*k+[-row[0]] for row in eq]
            sol=solve(a)
            if sol is None:continue
            x=sol[:4]
            assert all(2*loss(*(v+int(j==i) for j,v in enumerate(x)))-2*loss(*x)
                       ==2*(g[i]+sum(h*v for h,v in zip(H[i],x)))+H[i][i] for i in range(4))
            if all(l+sum(c*v for c,v in zip(row,x))>=0 for l,*row in cons):
                assert loss(*x)>=0,(x,loss(*x))
                count+=1
    assert count==(147 if small else 131)
    print('Mean polytope, case %d: %d stationary points including repetitions' %
          (0 if small else 1,count))
if __name__=='__main__':verify();verify(True)
