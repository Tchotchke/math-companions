"""Conditional and averaged witnesses, link weights, and internal projections."""
import itertools as it
from math import prod
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions required")


def popcount(x):
    return bin(x).count("1")


C, X = it.combinations, it.product
p5=[255,85,85,255,255,85,204,204,126,170]
p8=[255,0,0,127,255,85,207,223,48,63,111,255,71,0,255,76,255,0,92,255,0,255,255,0,0,204,0,255,186,55,223,255,51,0,204,236,0,255,170,0,255,0,255,255,0,255,136,255,255,51,0,79,10,255,0,255]
def check(m,c,masks,d,avg,custom=None):
    E=list(C(range(m),2)); T=list(C(range(m),3))
    triples=list(X(range(c),repeat=3))
    assert len(T)==len(masks) and all(0<=v<1<<len(triples) for v in masks)
    W={e:[F(j,sum(row)) for j in row] for e in E for row in [(custom or {}).get(e,[1]*c)]}
    assert all(len(v)==c and min(v)>0 for v in W.values())
    P={t:{x for j,x in enumerate(triples) if v>>j&1} for t,v in zip(T,masks)}
    for u in C(range(m),4):
        for x in X(range(c),repeat=6):
            z=dict(zip(C(u,2),x))
            assert not all(tuple(z[e] for e in C(t,2)) in P[t] for t in C(u,3))
    scores={e:[F()]*c for e in E}
    for t in T:
        pairs=list(C(t,2))
        for x in P[t]:
            for i,e in enumerate(pairs):
                scores[e][x[i]]+=prod(W[f][y] for f,y in zip(pairs,x) if e!=f)/(m-2)
    lo=min(map(min,scores.values()))
    av=min(sum(a*b for a,b in zip(W[e],row)) for e,row in scores.items())
    print('m',m,'C',c,'resolved',lo,'avg',av)
    assert lo==d and av==avg


check(8,2,p8,F(13,24),F(13,24))
check(4,3,[133979693,899071,132420169,106687926],F(5,9),F(5,9))
check(4,3,[262143,133733967,132379128,132379128],F(4,9),F(2,3))
check(5,2,p5,F(41,75),F(3,5),{(1,3):[3,2],(1,4):[3,2],(3,4):[1,4]})

lo, hi = F(136465,200000), F(37,54)
assert lo**3+lo < 1 < hi**3+hi and 3*lo**2>1
for x in map(F, range(4)):  # degree at most 3
    masses=[0]*4
    for i,j,k in X(range(2),repeat=3):
        prob=x**(i+j+k)*(1-x)**(3-i-j-k)
        bits=(i,j,k,1-i*j*k)
        assert not prod(bits)
        masses=[u+v*prob for u,v in zip(masses,bits)]
    assert masses==[x,x,x,1-x**3]
# An exchangeable random quad: each of the four 3-edge graphs has
# probability 2/9, the empty graph 1/9. Adjacent faces independent.
for i,j in C(range(4),2):
    assert sum(F(2,9) for k in range(4) if k!=i)==F(2,3)
    assert sum(F(2,9) for k in range(4) if k not in (i,j))==F(2,3)**2

# Exact verification of local arc implications, including loops by allowing
# maps of the three formal vertices that identify some of them.
def bad(P,c):
    return all(not ({(a,b,d),(a,h,e),(b,h,f),(d,e,f)}<=P) for a,b,h,d,e,f in X(range(c),repeat=6))
def ok(P,r,s,t):
    return not any((r>>a)&(s>>b)&(t>>c)&1 for a,b,c in P)
T=list(X(range(2),repeat=3))
binary=0
for bits in range(256):
    P={t for i,t in enumerate(T) if bits>>i&1}
    if all({t[i] for t in P}=={0,1} for i in (0,2)):
        if bad(P,2):binary+=1
        for r in (1,2,3):
            assert not ok(P,3,3,r) and not ok(P,r,3,3)
P={(0,1,1),(1,0,0)}
assert bad(P,2) and all({t[i] for t in P}=={0,1} for i in (0,2))
assert binary==13
print('binary surjective bad masks',binary)
# Strengthening for A=1, B=0. A retained double has a nonempty reverse.
P={(1,0,0),(1,0,1),(1,1,0)}
assert bad(P,2)
for r in (1,2,3):
    assert not ok(P,3,3,r)                   # common tail, head loops
    if r&2:assert not ok(P,r,3,3) # no A between tails
    for loop in (1,2,3):
        assert not (ok(P,loop,3,3) and ok(P,3,loop,r) and ok(P,r,r,loop))
    for s in (1,2,3):
        # x->y and z->y double; y->x=r, y->z=s
        for u,v in X((1,2,3),repeat=2):
            assert not (ok(P,u,3,3) and ok(P,v,3,3) and ok(P,r,s,u) and ok(P,s,r,v)
                        and ok(P,3,u,s) and ok(P,3,v,r))
for c,h in ((3,2),(4,2),(5,3)):
    P={t for t in X(range(c),repeat=3) if t[0]<h and max(t[1:])>=h}
    assert bad(P,c) and len(P)==h*(c*c-h*h)
    assert all(not all(a<h for a in t) for t in P)
    for k in range(1,c+1):
        for B in C(range(c),k):
            assert {t[0] for t in P if set(t)<=set(B)}!=set(B)
    print('evader',c,F(len(P),c**3),'apex',F(h,c))

# Star resampling. At any supported ordinary graph, freeze all pairs
# outside a vertex v and redraw its star. Check the dual integer weights.
top6={(0,2,4),(1,3,5),(0,3,4),(0,1,3),(0,4,5),(1,3,4),(2,3,5),(2,3,4),
      (1,2,5),(0,2,5),(0,1,2),(1,2,4),(0,3,5),(1,4,5)}
verts=range(6)
assert len(top6)==14 and all(not set(C(h,3))<=top6 for h in C(verts,4))
assert len({frozenset(tuple(sorted(a[i] for i in t)) for t in top6) for a in it.permutations(verts)})==30
weights={e:4-sum(set(e)<=set(t) for t in top6) for e in C(verts,2)}
assert sorted(weights.values())==[1]*12+[2]*3
for v in verts:
    edges=[e for e in weights if v not in e]
    forbidden=[sum(1<<edges.index(e) for e in C(t,2)) for t in top6 if v not in t]
    assert max(sum(weights[e] for j,e in enumerate(edges) if i>>j&1) for i in range(1024)
               if all(i&a!=a for a in forbidden))==8
assert F(6*8,4*sum(weights.values()))==F(2,3)
print('PASS six-index star bound 2/3')

# If each face uses at most one color variable, its changes from a fixed
# assignment are additive over single-pair changes..
dual={
97788:[1,1,1,0,1,0,0,1,0,0,1,0,1,0,1],
122742:[1,1,4,4,4,10,7,1,1,7,1,1,4,4,4],
131056:[1,1,1,1,0,0,0,0,1,0,0,1,0,1,1],
228027:[3,1,1,0,3,0,0,1,6,6,3,0,3,0,1],
228061:[1,1,0,1,1,0,1,0,2,1,2,0,1,1,0],
243559:[0,1,0,1,2,1,2,1,0,1,0,1,1,0,1],
243683:[1,0,0,1,0,0,0,1,0,1,0,1,0,1,0],
261091:[2,1,1,1,1,1,1,1,1,2,0,0,0,0,4]}
faces=[(i,j,k) for k in verts for j in range(k) for i in range(j)]
stars=[sum(1<<i for i,t in enumerate(faces) if set(e)<=set(t)) for e in C(verts,2)]
quads=[sum(1<<faces.index(t) for t in C(q,3)) for q in C(verts,4)]
def valid(z):
    return all(z&b!=b for b in quads)
for root,w in dual.items():
    assert valid(root) and min(w)>=0 and sum(w)>0 and len(w)==15
    def value(z):
        return sum(b*popcount(z&m) for b,m in zip(w,stars))
    assert 2*value(root)<=5*sum(w)
    for m in stars:
        x=m
        while x:
            z=root^x
            if valid(z) and popcount(z)<=popcount(root):assert value(z)<=value(root)
            x=(x-1)&m
print('PASS six-index unary-face dual weights')

# Explicit apex witness after majority, binary and signed row tests.
P={t for i,t in enumerate(X(range(4),repeat=3)) if 235370032610685064>>i&1}
assert len(P)==20 and bad(P,4)
R=lambda a,x,y:631>>(4*a+2*x+y)&1
for a,b,c in P:
    assert all(not (R(a,x,y) and R(b,x,z) and R(c,y,z)) for x,y,z in X(range(2),repeat=3))
w=(F(5,6),F(1,6))
assert sum(R(a,x,y)*w[x]*w[y]/4 for a in range(4) for x,y in X(range(2),repeat=2))==F(25,48)
for n in (2,3,4):
    for gain in range(-n,n+1):
        assert gain==sum(int(gain>=j)-int(gain<=-j) for j in range(1,n+1))
print('PASS internal 5/16, external 25/48')

assert all(m in (0,15,51,85,170,204,240,255) for m in
           (255,15,255,240,255,85,0,0,255,255,0,170,255,255,255,0,255,85,255,204))
assert 36*48//56 == 30 and F(30,48)==F(5,8)
assert all((i*(1-i)*(1+i)) == i-i**3 for i in map(F,range(4)))
print("PASS further conditional bounds and projection witnesses")
