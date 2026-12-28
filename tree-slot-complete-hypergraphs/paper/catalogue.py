"""Exact screen conditional on the stated literature and archive bounds."""
from pathlib import Path
from math import comb
from itertools import combinations as C
from fractions import Fraction as F

AFFINE_CEILING = F("15.29462511494704514995")

if not __debug__:
    raise RuntimeError("assertions required")

def cut(n,a,e):
    # Enclose the minimum on 0<s<=2. For e>=1 the unrestricted
    # minimum is here for n<=24. For e=0 the load forces s<=2.
    A=F(a**3*(168*e-6*n),7*n**4)
    B=3*F(a,n)**2
    if e==0:
        assert n==a
        # Two stationary points, the first a local min, second a max.
        assert A<0 and 3*A+2*B-B>0 and 27*(A+B/2)>AFFINE_CEILING
        l,r=F(0),F(1)
    else:
        assert A>=0
        l,r=F(0),F(1,2)
    for i in range(100):
        u=(l+r)/2
        if 3*A*u*u+2*B*u<B:l=u
        else:r=u
    assert A+B/r>0
    lo,hi=(1+l)**3*(A+B/r),(1+r)**3*(A+B/l)
    assert hi<AFFINE_CEILING or lo>AFFINE_CEILING
    return hi<AFFINE_CEILING

def ceil(x):
    return -((-x.numerator)//x.denominator)

def main(covers):
    # Published/table lower inputs, not independent lower-bound certificates.
    table={}
    count=0
    for row in Path(__file__).with_name('records.txt').read_text().splitlines():
        sn,sa,sl,se,*codes=row.split()
        n,a,lb,e=map(int,[sn,sa,sl,se])
        assert 5<=n<=24 and a<n and 0<lb<=e
        assert (n, a) not in table
        table[n,a]=(lb,e)
        if codes:
            E={tuple(int(c,24) for c in q) for q in codes}
            assert len(E)==e
            covers(n,a,4,E)
            count+=1
    print('catalogue',len(table),'block lists checked',count)
    open_cells=[]
    lower_table={}
    total=0
    for a in range(3,25):
        lower=0
        for n in range(max(5,a),25):
            total+=1
            L,U=table.get((n,a),(0,None))
            lower=max(L,n-a,ceil(F(5*n-6*a,2)),4*n-21*a//4,ceil(F(n*lower,n-4)))
            if a==3:lower=comb(n,4)
            if a==4 and n<=17: lower=max(lower,[1,3,7,14,30,50,84,126,185,259,357,476,627][n-5])
            lower_table[n,a]=lower
            if U:
                assert lower<=U
                assert not cut(n,a,U) or (n==2*a and U*2==7*a)
            if not cut(n,a,lower):continue
            lo,hi=lower,comb(n,4)
            while lo+1<hi:
                e=(lo+hi)//2
                if cut(n,a,e):lo=e
                else:hi=e
            assert not cut(n,a,hi)
            # Integer copies of the affine parameters reproduce the same optimum.
            if n==2*a and 2*lo==7*a:lo-=1
            if lo>=lower:open_cells.append((n,a,lower,lo))
    assert total==250 and len(open_cells)==37 and len(table)==105 and count==44
    print('n,a cells',total,'unresolved',len(open_cells))
    print('n,a,e_min,e_max',open_cells)
    # Any SQS with these orders has C(n,3)/4 edges. Small a is
    # impossible on the same lower inputs. Larger a only increases Phi.
    for n,a in [(10,5),(14,6),(16,6),(20,6),(22,7)]:
        e=comb(n,3)//4
        assert lower_table[n,a-1]>e and not cut(n,a,e)
    orders = []
    for row in Path(__file__).with_name('sqs.txt').read_text().splitlines():
        n,p,*codes=row.split()
        n,p=int(n),int(p)
        orders.append(n)
        E={tuple(sorted(x//p*p+(x+j)%p if x<n//p*p else x for x in map(lambda c:int(c,24),q)))
           for q in codes for j in range(p)}
        assert 4*len(E)==len({u for e in E for u in C(e,3)})==comb(n,3)
        a={10:5,14:6,16:7,20:8,22:8}[n]
        assert any(all(q not in E for q in C(s,4)) for s in C(range(n),a))
        covers(n,a,4,E)
        assert not cut(n,a,len(E))
        print('SQS',n,a,len(E))
    assert orders == [10, 14, 16, 20, 22]
    assert not cut(16,6,108) and not cut(16,4,476)
    return len(table), count, len(open_cells)
