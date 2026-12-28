"""Exact polynomial certificate for affine seeds with arbitrary root masses.
All subdivision arithmetic rounds downward to integer lower bounds.
"""
from itertools import combinations as C, combinations_with_replacement as R, permutations
from functools import lru_cache
from fractions import Fraction as F
from math import comb, prod
if not __debug__: raise RuntimeError('assertions required')

# Polarize into four arguments. The sorted octant 0 <= x_0 <= ... <= x_7 <= 5
# is the simplex of the nine step vectors below. All 495 multiset coefficients
# are lower bounds on the corresponding symmetric four-linear evaluations
# (with a homogeneous coordinate of 1). Use integer floors only on subdivision.
S=list(R(range(9),4))
J={s:i for i,s in enumerate(S)}
X=[(0,)*i+(5,)*(8-i) for i in range(9)]
D=5**4*2**12

def labellings():
    # Enumerate the orbit under all permutations of the eight labels.
    # Check orbit size from all permutations independently.
    E=[q for q in C(range(8),4) if q[0]^q[1]^q[2]^q[3]==0]
    def image(p):
        return tuple(sorted(tuple(sorted(p[i] for i in e)) for e in E))
    allE={image(p) for p in permutations(range(8))}
    assert len(allE)==30
    return sorted(allE)

def polar(s):
    # 24 * 700 times all non-edge terms with W replaced by 141/25.
    A=[X[i] for i in s]
    v=-24*9600
    for a in zip(*A):
        v-=24*25*prod(a)
        v-=6*4800*sum(x-1 for x in a)
        v+=4*1974*sum((x-1)*(y-1) for x,y in C(a,2))
    return v

@lru_cache(None)
def edge(s,e):
    # Permanent of the four rows restricted to e. A nested sequence of
    # eligible columns allows greedy counting, most constrained row first.
    return 625*prod(max(0,sum(u>=i for u in e)-k) for k,i in enumerate(reversed(s)))

@lru_cache(None)
def steps(i,j):
    # At stage k move argument k from i toward j on all rows with >=k i's.
    stages=[[] for k in range(4)]
    for r,s in enumerate(S):
        if i in s:
            t=list(s)
            t[t.index(i)]=j
            z=J[tuple(sorted(t))]
            for k in range(s.count(i)):stages[k].append((r,z))
    return stages

def child(Q,i,j,a,b):
    # Replace simplex vertex i by (a*i+b*j)/(a+b).
    L=Q.copy()
    for stage in steps(i,j):
        # Evaluate all rows before overwriting any of them.
        vals=[(a*L[r]+b*L[z])//(a+b) for r,z in stage]
        for (r,_),v in zip(stage,vals): L[r]=v
    return L

def certify(Q,V,depth=0):
    if min(Q)>=0:return 1
    assert depth<25
    # First cut at mean 1. Then bisect a long edge in a negative coefficient.
    hi=next((i for i in range(9) if sum(V[i])>8),None)
    lo=next((i for i in reversed(range(9)) if sum(V[i])<8),None)
    if hi is not None and lo is not None:
        i,j=hi,lo
        a,b=8-sum(V[j]),sum(V[i])-8
        assert int(a)==a and int(b)==b
        a,b=int(a),int(b)
    else:
        neg=S[Q.index(min(Q))]
        i,j=max(C(neg,2),key=lambda ij:sum((v-w)**2 for v,w in zip(V[ij[0]],V[ij[1]])))
        a=b=1
    assert i!=j and min(a,b)>0
    point=tuple(F(a*x+b*y,a+b) for x,y in zip(V[i],V[j]))
    total=0
    for u,v,c,d in [(i,j,a,b),(j,i,b,a)]:
        U=V.copy()
        U[u]=point
        total+=certify(child(Q,u,v,c,d),U,depth+1)
    return total

def univariate(poly,lo,hi):
    # Degree-n Bernstein coefficients over an interval by direct substitution.
    n=len(poly)-1
    coeff=[sum(poly[j]*comb(j,k)*lo**(j-k)*(hi-lo)**k for j in range(k,n+1))
           for k in range(n+1)]
    return min(sum(coeff[k]*F(comb(i,k),comb(n,k)) for k in range(i+1)) for i in range(n+1))

def prune():
    w=F(141,25)
    lam=F(1251,100)
    assert w*w-2*w<F(144,7)<(lam-F(48,7))**2-2*(lam-F(48,7))
    # h(y)+W^2/2 >=0 on [0,5].
    p=[w*w/2,-lam,w/2,0,-F(1,28)]
    assert all(univariate(p,i,i+1)>0 for i in range(5))
    # (h(y)+W*(5-y)*y-((5-y)*y)^2/2)/y >=0 up to 5/2.
    q=[5*w-lam,-(w+25)/2,5,-F(15,28)]
    assert all(univariate(q,F(i,2),F(i+1,2))>0 for i in range(5))

def main():
    prune()
    assert len(S) == len(J) == 495
    baseline=[polar(s) for s in S]
    total=0
    for E in labellings():
        Q=[D*(v+700*sum(edge(s,e) for e in E)) for v,s in zip(baseline,S)]
        total+=certify(Q,X)
    assert total == 19692
    print('Weighted affine inequality: 30 labelings,',total,'terminal simplices')
    return total

if __name__=='__main__': main()
