"""Python 3.9+, integer and rational certificates, no external imports.
Polynomial vectors have increasing powers. The two-variable table is indexed
by k, then exponent of x, then exponent of t. Never use assert under -O.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations
from math import comb, factorial, isqrt
import sys

if not __debug__:
    sys.exit("Assertions must be enabled")

P = {
 4: [[13,-12,3],[-27,21,-3],[18,-9],[-5]],
 5: [[-75,82,-30,4],[156,-156,48,-4],[-108,90,-18],[36,-20],[-7]],
 6: [[541,-660,295,-60,5],[-1125,1295,-525,90,-5],[780,-810,270,-30],
     [-270,230,-50],[60,-35],[-9]],
 7: [[-4683,6186,-3150,800,-105,6],[9738,-12330,5880,-1350,150,-6],
     [-6750,7965,-3375,630,-45],[2340,-2460,840,-100],[-540,465,-105],
     [90,-54],[-11]],
 8: [[47293,-66444,37191,-10920,1820,-168,7],
     [-98343,133693,-71295,19530,-2940,231,-7],
     [68166,-87885,43155,-10395,1260,-63],[-23625,28105,-12075,2310,-175],
     [5460,-5775,1995,-245],[-945,819,-189],[126,-77],[-13]]
}
H = {4:[1,-6,15,-13], 5:[1,-10,45,-95,75],6:[1,-15,105,-390,735,-541]}
ORDERS = list(range(5,102,2)) + [10**8+1,10**12+39,10**30+1,10**100+1]


def val(f,x):
    a=0
    for c in reversed(f):
        a=a*x+c
    return a


def mul(f,g):
    r=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            r[i+j]+=a*b
    return r


def shift(f,u):
    return [sum(comb(i,j)*f[i]*u**(i-j) for i in range(j,len(f))) for j in range(len(f))]


def coeffs(degree,func):
    # Interpolate in falling factorials, using forward differences.
    a=[func(i) for i in range(degree+1)]
    r=[0]*(degree+1)
    basis=[1]
    for j in range(degree+1):
        c,rem=divmod(a[0],factorial(j))
        assert not rem
        for i,b in enumerate(basis):
            r[i]+=b*c
        basis=mul(basis,[-j,1])
        a=[y-x for x,y in zip(a,a[1:])]
    return r


@lru_cache(None)
def stir(j,b):
    if b<0 or b>j:
        return 0
    if j==0:
        return 1
    return stir(j-1,b-1)+b*stir(j-1,b)


@lru_cache(None)
def F(j,t):
    term=1
    v=0
    for i in range(j+1):
        v+=stir(j,i)*term
        term*=t-2*i
    return v


def pairs(j,a):
    # Direct EGF of a actual pairs, independent of Stirling expansion.
    return sum(comb(a,i)*(-1)**(a-i)*2**i*i**j for i in range(a+1))


def numerator(k,t):
    return [F(k,t)]+[3*j*comb(k,j)*F(k-j,t) for j in range(1,k+1)]


def derivative(k,t,N):
    # Before division by 3kt, including the possible degree k term.
    v=N+[0]
    return [t*(j+1)*v[j+1]-3*(k-j)*v[j] for j in range(k+1)]


def formula_ok(k,table):
    if len(table)!=k or any(len(row)>k-j for j,row in enumerate(table)):
        return False
    # The unnormalized identity has degree at most k in t.
    for t in range(2,2*k+3,2):
        c=[val(row,t) for row in table]
        if derivative(k,t,numerator(k,t))!=[3*k*t*b for b in c]+[0]:
            return False
    return True


def check_formulas():
    for k,table in P.items():
        assert formula_ok(k,table) and table[-1]==[3-2*k]
        for a in range(1,k+2):
            for j in range(k+1):
                assert F(j,2*a)==pairs(j,a)
        assert sum(row[k-4] for row in table if len(row)>k-4)==-comb(k-1,3)
        if k in (5,6):
            # For every even t >= 2, P(1/2)>0>P(1). Coefficients x^j,
            # j>=2, nonpositive, so one sign change whatever the linear term.
            for x,sign in ((Q(1,2),1),(1,-1)):
                c=[sign*val([row[i] if i<len(row) else 0 for row in table],x)
                   for i in range(k)]
                a=shift(c,4)
                assert val(c,2)>0
                assert min(a)>=0 and a[0]>0
            assert all(max(shift(row,4)+[val(row,2)])<=0 for row in table[2:])
            assert min(shift(table[0],4)+[val(table[0],2)])>0
    for r in (2,4,6,22,100,10**8):
        for k in P:
            h=Q(F(k,r),r**k)
            assert isinstance(h,Q) and 0<h<=1 and r**k%h.denominator==0
            if k in H:
                assert h==val(H[k],Q(1,r))
            if r<=100:
                assert h==Q(pairs(k,r//2),r**k)
    wrong=[row[:] for row in P[5]]
    wrong[2][0]+=1
    assert not formula_ok(5,wrong)
    N=numerator(6,4)
    N[-1]//=6  # wrong j! in place of (j-1)!
    assert derivative(6,4,N)!=[72*val(row,4) for row in P[6]]+[0]
    print("P4..P8 symbolic derivative identities and even-order rational controls passed")


# Polynomial arithmetic over F_p. For irreducibility use the Frobenius test.
def trim(f,p):
    f=[c%p for c in f]
    while f and not f[-1]:
        f.pop()
    return f


def rem(f,g,p):
    f=trim(f,p)
    u=pow(g[-1],-1,p)
    while len(f)>=len(g):
        a=f[-1]*u%p
        for j,v in enumerate(g):
            f[len(f)-len(g)+j]=(f[len(f)-len(g)+j]-a*v)%p
        while f and not f[-1]:
            f.pop()
    return f


def coprime(f,g,p):
    while g:
        f,g=g,rem(f,g,p)
    return len(f)==1


def power(a,j,f,p):
    b=[1]
    while j:
        if j&1:
            b=rem(mul(b,a),f,p) if a and b else []
        j//=2
        if j and a:
            a=rem(mul(a,a),f,p)
    return b


def irreducible_mod(f,p):
    d=len(f)-1
    if d<2 or f[-1]%p==0:
        return False
    f=trim(f,p)
    x=[0,1]
    for i in range(1,d+1):
        x=power(x,p,f,p)
        if i<=d//2 and d%i==0:
            diff=x+[0,0]
            diff[1]-=1
            if not coprime(f,trim(diff,p),p):
                return False
    return x==[0,1]


def full_degree_mod(f,N,D,p):
    # Column i is N^i D^(d-1-i) in F_p[X]/f. A nonsingular matrix
    # proves independence over Q by reduction at a good prime.
    d=len(f)-1
    rows=[]
    for i in range(d):
        a=power(N,i,f,p)
        b=power(D,d-1-i,f,p)
        if not a or not b:
            return False
        row=rem(mul(a,b),f,p)
        rows.append(row+[0]*(d-len(row)))
    for j in range(d):
        i=next((i for i in range(j,d) if rows[i][j]),None)
        if i is None:
            return False
        rows[i],rows[j]=rows[j],rows[i]
        for i in range(j+1,d):
            u=rows[i][j]*pow(rows[j][j],-1,p)%p
            rows[i]=[(x-u*y)%p for x,y in zip(rows[i],rows[j])]
    return True


def primes():
    for i in range(2,5000):
        if all(i%j for j in range(2,isqrt(i)+1)):
            yield i


def check_degrees():
    assert not any(irreducible_mod(mul([1,1],[1,1,1]),p) for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47))
    for k,table in P.items():
        used=[]
        for r in ORDERS:
            t=r-3
            f=[val(c,t) for c in table]
            signs=[v>0 for v in f if v]
            assert signs[0] and not signs[-1] and sum(i!=j for i,j in zip(signs,signs[1:]))==1
            assert val(f,1)<0
            N=numerator(k,t)
            D=[comb(k,i)*3**i*t**(k-i) for i in range(k+1)]
            p=next((p for p in primes() if irreducible_mod(f,p) and full_degree_mod(f,N,D,p)),None)
            assert p is not None,(k,r)
            assert not full_degree_mod(f,D,D,p)  # constant 1
            used.append(p)
        print("k=%d degree(x*)=degree(G*)=%d for %d orders. Witness primes in order:"%
              (k,k-1,len(used)),*used)


def cycle_counts(k,m,signs):
    # Count successful transformed sequences with a forbidden predecessor.
    ways=[0]*(k+1)
    def visit(seen,j):
        ways[j]+=1
        if j<k:
            for a in range(m):
                if (a+signs[j])%m not in seen:
                    visit(seen|{a},j+1)
    visit(set(),0)
    return ways


def five_cycle(k):
    C=[1,5,20,65,180,450,1060][:k+1]
    for signs in product((1,-1),repeat=k):
        assert cycle_counts(k,5,signs)==C
        assert cycle_counts(k,3,signs)==[1]+[3*i for i in range(1,k+1)]
    # R=r-5. Cross-multiply G(1) minus the five-cycle value at y.
    # The resulting polynomial in y has coefficients of degree <=2k in R.
    def diff(R,j):
        return (sum(numerator(k,R+2))*comb(k,j)*5**j*R**(k-j)
                -(R+5)**k*comb(k,j)*C[j]*F(k-j,R))
    assert diff(0,k)>0  # pure 5-cycle
    for lo in [2,4]:
        # Check R=2 directly and R>=4 by shifting the polynomial.
        def translated(j):
            if lo==2:
                return [diff(2,j)]
            return coeffs(2*k,lambda a:diff(lo+a,j))
        a=[translated(j) for j in range(k+1)]
        for rev in [False,True]:
            # y=1+z or y=1/(1+z) after multiplication by (1+z)^k
            b=a[::-1] if rev else a
            c=list(zip(*(shift(row,1) for row in zip(*b))))
            assert all(min(row)>=0 and row[0]>0 for row in c[2:]),(k,lo,rev,c)
            disc=[4*x-y for x,y in zip(mul(c[0],c[2]),mul(c[1],c[1]))]
            assert min(disc)>=0 and disc[0]>0 and min(c[0])>=0
    print("k=%d five-cycle counts"%k,C,"strictly below G(1) for every admissible common weight")


def block(k,signs,kind):
    # One representative per unordered pair of rows, modulo component symmetry.
    a=[0,1]
    for s in signs:
        a.append((a[-1]+s)%3)
    def pair(b):
        return [tuple(b+(i+j)%2 for j in range(k-1)) for i in range(2)]
    if kind=='pp':
        return pair(0)+pair(2),(0,2),0
    rows=[tuple((i+j)%3 for j in a) for i in range(3)]+pair(3)
    return rows,{'tt':(0,1),'tp':(0,3),'pair':(3,4)}[kind],3


def packed_counts(k,rows,swap,c,mask):
    # x=(1+2w)/(2+2w), exchange fraction z/(1+z) of the smaller mass.
    # Encode z,w by powers of 2^40. Degree in either variable <= k.
    # All coefficients nonnegative, sum at each size <= C(k,j)*40^j.
    assert k<=6 and len(rows)<=5 and 41**k<2**40
    z=1<<40
    w=z**(k+1)
    terms=[]
    for i,row in enumerate(rows):
        v=1+2*w if i<c else 2+2*w
        if i not in swap or mask==0:
            terms.append((row,v*(1+z)))
        else:
            row2=rows[sum(swap)-i]
            changed=tuple(row2[j] if (mask<<1)>>j&1 else row[j] for j in range(k-1))
            s=1+2*w if min(swap)<c else v
            terms.extend([(row,v+(v-s)*z),(changed,s*z)])
    # For each chosen atom, intersect all future sets of eligible atoms.
    N=len(terms)
    go=[[sum(1<<j for j,(row,_) in enumerate(terms) if row[i]!=a)
         for a in range(len(rows))] for i in range(k-1)]
    nxt=[[[go[i][row[l-1]] for l in range(i+1,k)] for row,_ in terms] for i in range(k-1)]
    vals=[v for _,v in terms]
    ans=[0]*(k+1)
    def visit(i,j,choices,total):
        ans[j]+=total
        for b,allowed in enumerate(choices):
            h=i+b
            while allowed:
                bit=allowed&-allowed
                r=bit.bit_length()-1
                allowed-=bit
                if h+1==k:
                    ans[j+1]+=total*vals[r]
                else:
                    visit(h+1,j+1,[v&t for v,t in zip(choices[b+1:],nxt[h][r])],total*vals[r])
    visit(0,0,[(1<<N)-1]*k,1)
    return ans


def swaps(k):
    num=0
    for kind in ('tt','pair','pp','tp'):
        for signs in product([1,-1],repeat=k-3 if kind!='pp' else 0):
            rows,swap,c=block(k,signs,kind)
            ref=packed_counts(k,rows,swap,c,0)
            z=1<<40
            w=z**(k+1)
            for j in range(k+1):
                raw=F(j,4)*(2+2*w)**j if not c else sum(
                    comb(j,i)*(3*i if i else 1)*F(j-i,2)*(1+2*w)**i*(2+2*w)**(j-i)
                    for i in range(j+1))
                assert ref[j]==raw*(1+z)**j*comb(k,j)
            for mask in range(1,1<<(k-2)):
                num+=1
                alt=packed_counts(k,rows,swap,c,mask)
                for j,(x,y) in enumerate(zip(ref,alt)):
                    diff={}
                    for l in range(j+1):
                        for i in range(j+1):
                            h=40*((k+1)*l+i)
                            d=((x>>h)%z)-((y>>h)%z)
                            assert d>=0,(k,kind,signs,mask,j,l,i,d)
                            diff[l,i]=d
                    # Strictness from taking every position in this component,
                    # for any 0<exchange fraction<1, including x=1/2 and x=1.
                    if j==k:
                        for l in (0,k):
                            assert any(diff[l,i]>0 for i in range(1,k))
    assert num=={5:91,6:375}[k]
    print("k=%d checked %d two-row families coefficientwise on the full rectangle"%(k,num))


def bracket(k,t):
    # Rational bounds with no evaluation at an approximate stationary point.
    f=[val(row,t) for row in P[k]]
    lo,hi=Q(1,2),Q(1)
    for _ in range(10*t.bit_length()+64):
        m=(lo+hi)/2
        if val(f,m)>0:
            lo=m
        else:
            hi=m
    N=numerator(k,t)
    assert min(N)>=0
    g1=Q(sum(N),(t+3)**k)
    a=val(N,lo)/(t+3*hi)**k-g1
    b=val(N,hi)/(t+3*lo)**k-g1
    assert 0<a<=b
    def decimal(x,y):
        scale=10**10
        d=x*scale//1
        assert d==y*scale//1
        return "%d.%010d"%(d//scale,d%scale)
    r=t+3
    print("k=%d r=%d x*=%s r^6 gain=%s (truncated)"%(k,r,decimal(lo,hi),decimal(a*r**6,b*r**6)))


def congruences():
    # Independent symbolic stress checks for the exceptional prime-power
    # computations in the manuscript. These finite tests do not prove the lemmas.
    def delta(j):
        return [sum(comb(j,i)*stir(i,b) for i in range(j)) for b in range(j+1)]
    def scaled(n,t,x):
        return sum(comb(n,j)*x**j*((j+1)*F(n-j,t)-3*j*(F(n+1-j,t)//t))
                   for j in range(n+1))-F(n+1,t)//t
    for n in range(4,45,2):
        raw=shift(coeffs(n,lambda s:scaled(n,s+1,1)),-1)
        target=delta(n) if n%4==0 else [0,0]+delta(n-2)
        assert all((a-2*b)%4==0 for a,b in zip(raw,target))
        assert any(a%4 for a in raw)
    # At beta=1 or -1, t=1+1/h, y=beta*(1+(m-1)h^2).
    # Clear negative powers by substituting u=1/h and multiplying by u^n.
    # The coefficient h^i of H is then coefficient 2n-i in this polynomial.
    for p,a,m in [(3,2,1),(3,2,2),(3,2,4),(3,3,1),(3,3,2),
                  (3,4,1),(5,2,1),(5,2,2),(7,2,1)]:
        n=p**a*m
        ell=p**(a-1)
        for beta in ([1] if m%2 else [1,-1]):
            def at(u):
                t=1+u
                v=beta*(u*u+m-1)-u*t
                co=[comb(n,j)*((j+1)*F(n-j,t)-3*j*(F(n+1-j,t)//t))
                    for j in range(n+1)]
                co[0]-=F(n+1,t)//t
                return sum(c*v**j*u**(n-j) for j,c in enumerate(co))
            poly=coeffs(2*n,at)
            assert all(c%(p*p)==0 for c in poly[2*n-2*ell+1:])
            assert (poly[2*n-2*ell]-p*m*m)%(p*p)==0
    print("Prime-power identities checked through n=44 at 2 and on odd powers up to n=81")


def closure_checks(k):
    # In original label coordinates, follow a miss path through ordinary
    # states. The tag supplies only the first and last symbols.
    for signs in product([1,-1],repeat=k-3):
        rows=block(k,signs,'tp')[0]
        inverse=[{row[j]:i for i,row in enumerate(rows)} for j in range(k-1)]
        def coord(i,j):
            return j-(i<j)
        def closes(root,path,left,right):
            prev=root
            for v,w in zip(path,path[1:]+(root,)):
                state=inverse[coord(v,prev)][left]
                left=rows[state][coord(v,w)]
                prev=v
            return left==right
        for i,j in combinations(range(k-1),2):
            for a,b in product(range(3),repeat=2):
                x,y=rows[a][i],rows[b][j]
                assert (closes(i,(i+1,j+1),x,y)+closes(i+1,(i,j+1),x,y))==int(a!=b)
        for root in range(k):
            nbr=[p for p in range(k) if p!=root]
            for group in combinations(range(k-1),3):
                trials=[]
                for i,j in combinations(group,2):
                    path=(nbr[i],nbr[sum(group)-i-j],nbr[j])
                    for a,b in product(range(5),repeat=2):
                        if a>=3 or b>=3:
                            assert closes(root,path,rows[a][i],rows[b][j])==(a==b)
                    trials.append([closes(root,path,row[i],row[j]) for row in rows])
                assert list(map(sum,zip(*trials)))==[2,2,2,3,3]
    print("k=%d all sign patterns, grouped closures and triangle witnesses passed"%k)




def tag_derivatives(k,r):
    # At x=x*, compare every off-support gradient to k*G. Evaluate at
    # opposite ends of a dyadic bracket after clearing the common scale.
    t=r-3
    f=[val(c,t) for c in P[k]]
    lo,den=0,1
    for _ in range(64):
        lo*=2
        den*=2
        if val(f,Q(lo+1,den))>0:
            lo+=1
    assert val(f,Q(lo,den))>0>val(f,Q(lo+1,den))
    Nlo=sum(c*lo**i*den**(k-i) for i,c in enumerate(numerator(k,t)))
    dhi=t*den+3*(lo+1)
    h=k-1
    for signs in product([1,-1],repeat=k-3):
        rows=block(k,signs,'tp')[0]
        for i in range(5,r,2):
            rows += [tuple(i+(j+l)%2 for j in range(h)) for l in (0,1)]
        def idx(a):
            return sum(x*r**i for i,x in enumerate(a))
        def label(i,j):
            return j-(j>i)
        support={idx(row) for row in rows}
        raw=[0]*r**h
        # Delete one position, enumerate successful partial assignments.
        for root in range(k):
            pos=[i for i in range(k) if i!=root]
            def visit(j,letters,index,w):
                if j==h:
                    raw[index]+=w
                    return
                p=pos[j]
                for a,row in enumerate(rows):
                    if all(row[q]!=letters[l][p-1] for l,q in enumerate(pos[:j])):
                        visit(j+1,letters+[row],index+r**j*row[label(p,root)],
                              w*(lo+1 if a<3 else den))
            visit(0,[],0,1)
        # For each axis sum over all forbidden values except the tag value.
        for i in range(h):
            stride=r**i
            for b in range(0,len(raw),r*stride):
                for j in range(b,b+stride):
                    group=raw[j:j+r*stride:stride]
                    total=sum(group)
                    raw[j:j+r*stride:stride]=[total-v for v in group]
        assert min(raw[i] for i in support)*dhi>=k*Nlo
        off=max((v,i) for i,v in enumerate(raw) if i not in support)
        assert off[0]*dhi<k*Nlo,(k,r,signs,off)
    print("k=%d r=%d all %d off-support gradients strictly smaller"%
          (k,r,(r**h-r)*2**(k-3)))


if __name__=='__main__':
    check_formulas()
    check_degrees()
    congruences()
    for k in range(4,9):
        closure_checks(k)
    for k in (5,6):
        five_cycle(k)
        for r in [5,7,9,101,10**8+1]:
            bracket(k,r-3)
        for r in (5,7):
            tag_derivatives(k,r)
        swaps(k)
