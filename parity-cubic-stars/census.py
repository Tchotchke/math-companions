"""Exact three-color m=4 optimization. All Bernstein computations are integral."""
from itertools import combinations, product


def census():
    T = [t for t in product(range(3),repeat=4) if all(x!=y for x,y in zip(t,t[1:]))]
    def bits(t):
        D = [0]*9
        for a,b in combinations(range(4),2):
            x,y = (3-b)*3+t[a], (2-a)*3+t[b]
            D[x] |= 1<<y
            if b!=a+1:
                D[y] |= 1<<x
        return D
    size = [bin(i).count("1") for i in range(512)]
    def clique(D,S,k):
        if k==1:
            return S!=0
        if size[S]<k:
            return False
        s = S
        while s:
            a = s & -s
            if clique(D,S & D[a.bit_length()-1],k-1):
                return True
            s -= a
        return False
    Ds = [bits(t) for t in T]
    # Count x_j^2 x_k^2 (absent i) and x_i^2 x_j x_k (repeated i).
    idx = [(next(i for i in range(3) if i not in t) if len(set(t))<3 else
            3+next(i for i in range(3) if t.count(i)==2)) for t in T]
    forms = set()
    coef = [0]*6
    def dfs(D,i):
        forms.add(tuple(coef))
        total = 1
        for j in range(i,len(T)):
            E = [x|y for x,y in zip(D,Ds[j])]
            if clique(E,511,4):
                continue
            coef[idx[j]] += 1
            total += dfs(E,j+1)
            coef[idx[j]] -= 1
        return total
    total = dfs([0]*9,0)
    keep = []
    for p in sorted(forms,key=sum,reverse=True):
        if not any(all(a<=b for a,b in zip(p,q)) for q in keep):
            keep.append(p)
    types = set(tuple(sorted(zip(p[:3],p[3:]))) for p in keep)
    assert (total,len(forms),len(keep),len(types))==(37738,1322,47,11)
    return types


def mul(poly, linear):
    ans = {}
    for p,m in poly.items():
        for i,v in enumerate(linear):
            key = tuple(a+int(j==i) for j,a in enumerate(p))
            ans[key] = ans.get(key,0)+m*v
    return ans


def cert(form, rows=((1,0,0),(0,1,0),(0,0,1)), depth=0):
    # rows give original variables as linear forms on the current subtriangle.
    assert depth<12
    total = tuple(map(sum,zip(*rows)))
    poly = {(0,0,0):54}
    for _ in range(4):
        poly = mul(poly,total)
    for i,(a,b) in enumerate(form):
        x,y,z = rows[i],rows[(i+1)%3],rows[(i+2)%3]
        for c,L in [(a,(y,y,z,z)), (b,(x,x,y,z))]:
            m = {(0,0,0):343*c}
            for f in L:
                m = mul(m,f)
            for key,num in m.items():
                poly[key] -= num
    if min(poly.values())>0:
        return depth
    # Barycentric coordinates multiplied by two, so no rounding.
    A,B,C = (2,0,0),(0,2,0),(0,0,2)
    D,E,F = (1,1,0),(0,1,1),(1,0,1)
    def sub(vertices):
        return tuple(tuple(sum(u*v for u,v in zip(row,p)) for p in vertices) for row in rows)
    return max(cert(form,sub(tri),depth+1) for tri in ((A,D,F),(D,B,E),(E,F,C),(D,E,F)))


def certify():
    types = census()
    types.remove(((0,4),(0,4),(2,0)))
    # Exceptional form <= s^3 - (7/8)s^4 with s=x+y.
    # 432-2744s^3+2401s^4 = (7s-6)^2 (49s^2+28s+12).
    p = [36,-84,49]
    q = [12,28,49]
    assert [sum(p[i]*q[j] for i in range(3) for j in range(3) if i+j==k)
            for k in range(5)]==[432,0,0,-2744,2401]
    depth=max(cert(t) for t in types)
    assert depth==2
    print("m=4, <=3 colors: 37738 bad palettes, 11 maximal forms up to permutation,",
          "max depth",depth,"optimum 54/343")


if __name__=='__main__':
    certify()
