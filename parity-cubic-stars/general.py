"""Exact, solver-free replay of the finite claims in the general bound."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial

assert __debug__, 'assertions required'

# F_k coefficients in descending powers of s, omitting the final zero for k>0.
coeff = [(1,), (1,), (1, -1), (1, -3, 3), (1, -6, 15, -13),
         (1, -10, 45, -95, 75), (1, -15, 105, -390, 735, -541)]


def polynomial(k):
    # Stirling formula in ascending powers.
    p, y = [int(k == 0)] + [0]*k, [1]
    for j in range(1, k+1):
        y = [a - 2*(j-1)*b for a,b in zip([0]+y, y+[0])]
        onto = sum((-1)**(j-i)*comb(j, i)*i**k for i in range(j+1))
        assert onto % factorial(j) == 0
        for i,a in enumerate(y):
            p[i] += a*(onto//factorial(j))
    return p


def egf(k, s):
    # A F' = (s/2) A' F for the series F=A^(s/2).
    f = [1]
    for j in range(k):
        f.append(sum(comb(j,i)*(s*f[i] - (2*f[i+1] if i<j else 0))
                     for i in range(j+1)))
    return f


def expansions():
    for k in range(17):
        p = polynomial(k)
        if k:
            assert p[-1] == 1 and p[0] == 0 and (-1)**(k-1)*p[1] > 0
        if k >= 3:
            assert p[-2:] == [-comb(k,2), 1]
            assert p[-3] == comb(comb(k,2), 2)
        if k <= 6:
            assert p[::-1] == list(coeff[k]) + [0]*int(k>0)
        for s in range(k+2):
            assert egf(k,s)[k] == sum(v*s**i for i,v in enumerate(p))
        if k < 4:
            continue
        b, n = comb(k,4), comb(k,2)
        D = [a - (3*j if j else 1) for j,a in enumerate(egf(k,3))]
        assert D[:5] == [0,0,0,0,3]
        # Polynomials in t with ascending coefficients.
        gap, derivative = [0]*(k+1), [0]*(k+1)
        for j in range(k+1):
            for i,v in enumerate(polynomial(k-j)):
                gap[i] += comb(k,j)*D[j]*v
                derivative[i] -= j*comb(k,j)*D[j]*v
        assert gap[k-4:] == [3*b,0,0,0,0]
        assert derivative[k-4:] == [-12*b,0,0,0,0]
        if k <= 6:
            assert gap[:k-3] == {4:[3], 5:[3,15], 6:[33,-27,45]}[k]
        # Check the t^-2 expansion coefficient in G for 3 values of x
        # (degree at most two). The contribution from the denominator
        # uses the first two binomial coefficients for exponent -k.
        for x in range(3):
            a1 = -n + 3*k*x
            a2 = comb(n,2) - 3*k*comb(k-1,2)*x + 6*n*x*x
            assert a1-3*k*x == -n
            assert a2-3*k*x*a1+9*comb(k+1,2)*x*x == comb(n,2)+6*n*x-3*n*x*x
        shift = Q(2*b,n)
        assert 12*b*shift-3*n*shift**2 == Q(12*b*b,n)
        # Independent binomial convolution of the formal 3-color power.
        for t in range(k+1):
            a = egf(k,t)
            full = egf(k,t+3)[k]
            weights = [a[k]]+[comb(k,j)*3*j*a[k-j] for j in range(1,k+1)]
            assert full-sum(weights) == sum(v*t**i for i,v in enumerate(gap))
            assert sum(j*comb(k,j)*a[k-j]*egf(k,3)[j] for j in range(k+1))*(t+3) == 3*k*full
    print('EGFs and polynomial identities OK. H_3 through H_6:', coeff[3:])


def labels(r, k):
    p = [i^1 for i in range(r)]
    if r%2:
        p[-3:] = [r-2,r-1,r-3]
    rows = []
    for a in range(r):
        row = []
        for j in range(k-1):
            row.append(a)
            a = p[a]
        rows.append(tuple(row))
    return rows


def direct_counts():
    # Test the original label indices, without the position normalization.
    for k in range(3,7):
        for r in range(2,8):
            rows = labels(r,k)
            t = r if r%2==0 else r-3
            counts = [0]*(k+1)
            edges = list(combinations(range(k),2))
            for word in product(range(r),repeat=k):
                if all(rows[word[i]][j-1]!=rows[word[j]][i] for i,j in edges):
                    counts[sum(a>=t for a in word)] += 1
            f = egf(k,t)
            assert counts == [f[k]] + [(r%2)*comb(k,j)*3*j*f[k-j] for j in range(1,k+1)]
        # Two-state normalized and three-state normalized word counts.
        for m in [2,3]:
            for j in range(1,k+1):
                good = sum(all((w[b]-w[a]) % m != m-1 for a,b in combinations(range(j),2))
                           for w in product(range(m),repeat=j))
                assert good == (2 if m==2 else 3*j)
    print('Raw label counts OK for k=3..6 and r=2..7, by power of x.')


def graph_checks(k):
    # Compare the original IE and the ordered forest grouping. A component
    # has an id and a bit per vertex for the parity of the tree path.
    edges = list(combinations(range(k),2))
    n = len(edges)
    rank_sum, grouped = [0]*k, [0]*k
    classes = Counter()
    interval = {}
    rank4 = Counter()
    for m in range(1 << n):
        parts, bit = list(range(k)), [0]*k
        tree = active = size = s = 0
        bip = True
        adj = [0]*k
        for e,(a,b) in enumerate(edges):
            take = m>>e & 1
            if take:
                size += 1
                adj[a] |= 1<<b
                adj[b] |= 1<<a
            if parts[a] == parts[b]:
                active |= 1<<e
                if take and bit[a] == bit[b]:
                    bip = False
            elif take:
                s += 1
                tree |= 1<<e
                old, flip = parts[b], 1^bit[a]^bit[b]
                for i in range(k):
                    if parts[i] == old:
                        parts[i] = parts[a]
                        bit[i] ^= flip
        assert m == tree | (m & active)
        classes[tree] += 1
        if bip:
            rank_sum[s] += (-1)**size
            if s == 4:
                rank4[size] += 1
        if m == tree:
            beta = not any((active>>e & 1) and bit[a]!=bit[b] for e,(a,b) in enumerate(edges))
            grouped[s] += (-1)**s * int(beta)
            interval[tree] = 2**bin(active).count('1')
        # Test the only local obstruction step, even on disconnected graphs.
        complete = all(bool(adj[a]>>b&1) == (parts[a]==parts[b] and bit[a]!=bit[b])
                       for a,b in edges)
        if not complete:
            tri = any(adj[a] & adj[b] for a,b in edges if adj[a]>>b & 1)
            badpath = any(not (adj[a]>>b&1) and adj[c] & adj[b]
                          for a,b in edges for c in range(k) if adj[a]>>c&1)
            assert tri or badpath
    assert classes == interval
    assert rank_sum == grouped == list(coeff[k])
    if k==5:
        assert rank4 == {4:125, 5:60, 6:10}
    print('k=%d: all %d graphs, %d forest intervals, signed coefficients %s' %
          (k, 1<<n, len(classes), rank_sum))


def constants():
    # Geometric series and the two differentiated geometric series at 1/2.
    z = Q(1,2)
    assert (2-z)/(1-z)**2 == 6 and 1/(1-z)**3 == 8 and 1/(1-z)==2
    for k in range(4,101):
        h,n = k-1,comb(k,2)
        M = k*n
        # Coefficient of E after using A0 <= 2E and sum L <= 2(h-2)E.
        assert 2*2 + 4*2*(h-2) + 2*2*(h-1) <= 12*h
        K = max(n*n*h*(6+96*M),2*n**3*M,8*n**4*M)
        assert K>=n*(M+2)
        q = Q(1,2*K)
        assert n*(M+2)*q<=z and K*q==z
        assert n*n*(6*h+8*12*h*M)*q<=z
        assert n**3*M*q/(1-n*M*q)<=z and 4*n**4*M*q/(1-n*M*q)<=z
        if k<=6:
            assert 2*K == {4:498960,5:8000000,6:72900000}[k]
            print('k=%d: sufficient r cutoff %d' % (k,2*K))


def assignment_checks():
    # Hall support dichotomy for every support through order four.
    for r in (2,3,4):
        matchings = [sum(1<<(i*r+j) for i,j in enumerate(p))
                     for p in permutations(range(r))]
        low = (1<<r)-1
        for mask in range(1<<(r*r)):
            if any(mask & p == p for p in matchings):
                continue
            # A deficient row set proves total <= r-1 when row/col sums <= 1.
            unions = [0]*(1<<r)
            for a in range(1,1<<r):
                one = a & -a
                unions[a] = unions[a-one] | ((mask>>((one.bit_length()-1)*r)) & low)
                if bin(unions[a]).count('1') < bin(a).count('1'):
                    break
            else:
                raise AssertionError(mask)
    # At assignment r-1 there need be no permutation tensor. Double
    # the masses of this order-three example to keep the entries integral.
    T = [(0,0,0),(0,1,1),(1,0,1),(1,1,0),(2,2,2),(2,2,2)]
    for a,b in combinations(range(3),2):
        assert Counter(row[a] for row in T)=={0:2,1:2,2:2}
        assert max(sum(p[row[a]]==row[b] for row in T)
                   for p in permutations(range(3)))==4
    assert not any(all(len(set(col))==3 for col in zip(*rows))
                   for rows in combinations(T,3))
    for r in (3,5,7):
        ps = list(permutations(range(r)))
        for p in ps:
            if all(i!=a for i,a in enumerate(p)):
                assert sum(p[p[i]]!=i for i in range(r)) >= 3
        if r>5:
            continue
        # Minimize over v by a triangle inequality, attained at v=u.
        for p,u in product(ps,repeat=2):
            fixed = sum(i==a for i,a in enumerate(p))
            assert (sum(p[i]!=u[i] for i in range(r)) +
                    sum(u[p[i]]!=i for i in range(r)) + 3*fixed) >= 3
    # Direct contractions with fractional triple laws of uniform marginals.
    # Ordered incidence index of j at i is j - [j>i].
    def contraction(rows, cycle):
        return sum(all(t[l][j-int(j>i)] == t[(l+1)%len(t)][i-int(i>j)]
                       for l,(i,j) in enumerate(zip(cycle,cycle[1:]+cycle[:1])))
                   for t in product(*(rows[i] for i in cycle)))
    for r in (3,5):
        for rep in range(4):
            rows = [[(a, (a+i+d)%r, (a+d*(i+rep)+rep)%r)
                     for a in range(r) for d in range(2)] for i in range(4)]
            cost = sum(r-Q(contraction(rows,c),16) for c in
                       [(0,1,2,3),(0,1,3,2),(0,2,1,3)])
            cost += 3*sum(Q(contraction(rows,c),8) for c in combinations(range(4),3))
            assert cost >= 3
    print('Hall support, permutation losses and fractional contractions OK.')


def five_certificate():
    # Rows of the forest and leaf-extension certificate. Edge strings
    # encode labeled representatives on vertices 0,1,2,3,4.
    edges = list(combinations(range(5),2))
    def orbit(s):
        return {sum(1<<edges.index(tuple(sorted([p[int(a)],p[int(b)]])))
                    for a,b in s.split()) for p in permutations(range(5))}
    forest = [
        ('',1,1,0), ('01',10,-1,0), ('01 02',30,1,0), ('01 23',15,1,0),
        ('01 02 03',20,-1,0), ('01 12 23',60,Q(-3,4),Q(-1,4)),
        ('01 12 34',30,-1,0), ('01 02 03 04',5,1,0),
        ('01 02 03 14',60,Q(3,4),Q(1,6)), ('01 12 23 34',60,Q(2,3),Q(1,3))]
    tri,paw = '01 02 12','01 02 12 03'
    # c(u) is interpolated between c(0), c(1/2).
    extensions = [(tri,'03',Q(1,3),Q(1,6)), (tri,'34',Q(1,2),Q(5,12)),
                  (paw,'04',0,Q(-1,6)), (paw,'14',Q(-1,6),Q(-1,6)),
                  (paw,'34',Q(-1,4),Q(-1,4)), ('01 12 23 03','04',Q(-1,4),Q(-1,4)),
                  ('01 02 03 12 13 23','04',Q(5,12),Q(1,2))]
    evaluations = []
    for u in (Q(0),Q(1,4),Q(1,2)):
        values = [Q(0)]*1024
        expected = [0]*5
        for s,count,a,b in forest:
            terms = orbit(s)
            assert len(terms)==count
            expected[len(s.split())] += count*(a+b*u)
            for mask in terms:
                values[mask] += a+b*u
        assert expected == [1,-10,45,-95-15*u,90+30*u]
        for s,extra,a,b in extensions:
            c = a+2*u*(b-a)
            assert set(extra)-set(s)
            before,after = orbit(s),orbit(s+' '+extra)
            for mask in after:
                values[mask] += c*(1+2*u)
            for mask in before:
                values[mask] -= c*u*Q(len(after),len(before))
        for s,c in [(tri,-1), ('01 12 23',-1), ('01 12 23 03',4)]:
            for mask in orbit(s):
                values[mask] += Q(c,24)
        # Sum monomial coefficients over the subsets of each graph.
        for e in range(10):
            for m in range(1024):
                if m>>e&1:
                    values[m] += values[m^(1<<e)]
        values[0] -= 1  # Empty-graph indicator, after summing subsets.
        evaluations.append(values)
    for a,m,b in zip(*evaluations):
        assert min(a,2*m-(a+b)/2,b)>=0
    print('Balanced k=5 stability certificate: all 3072 Bernstein coefficients OK.')


def differences(z, r):
    # Substitute w_i <- y_i+w_{i+1} in increasing i. Variable r-1
    # at the end is y_{r-1}. Each monomial is a sorted multiset.
    for a in range(r-1):
        out = Counter()
        for m,c in z.items():
            t = m.count(a)
            i = m.index(a) if t else len(m)
            for j in range(t+1):
                monomial = m[:i]+(a,)*(t-j)+(a+1,)*j+m[i+t:]
                out[monomial] += comb(t,j)*c
        z = out
    return z


def weights_and_derivatives():
    for r in (2,4,6):
        H = Q(egf(5,r)[5],r**5)
        assert H == {2:Q(1,16),4:Q(31,256),6:Q(29,144)}[r]
        # Sort the weights. Conjugating the permutation realizes every
        # ordering. Use raw words since arbitrary weights can break
        # invariance under the position-dependent normalization.
        total = Counter(tuple(sorted(t)) for t in product(range(r),repeat=5))
        num = 0
        for p in permutations(range(r)):
            z = Counter({m:H.numerator*c for m,c in total.items()})
            for a,b,c,d,e in product(range(r),repeat=5):
                if (b!=a and c not in (b,p[a]) and d not in (c,p[b],p[p[a]]) and
                        e not in (d,p[c],p[p[b]],p[p[p[a]]])):
                    z[tuple(sorted((a,b,c,d,e)))] -= H.denominator
            diff = differences(z,r)
            assert min(diff.values())>=0
            paired = all(p[i]!=i and p[p[i]]==i for i in range(r))
            assert (diff[(r-1,)*5]==0) == paired
            assert all(diff[(i,)*5]>0 for i in range(r-1))
            num += 1
        assert num==factorial(r)

        # For each possible new label vector and each inserted position,
        # derive its 4 forbidden symbols directly from the raw test. Bit
        # masks then count legal completions by 4 ordinary paired colors.
        rows = labels(r,5)
        hist = Counter()
        for v in range(5):
            rest = [i for i in range(5) if i!=v]
            ban = [[0]*r for _ in rest]
            count = 0
            for t in product(rows,repeat=4):
                if any(t[i][rest[j]-1]==t[j][rest[i]] for i,j in combinations(range(4),2)):
                    continue
                for j in range(4):
                    ban[j][t[j][v-int(rest[j]<v)]] |= 1<<count
                count += 1
            assert count==egf(4,r)[4]
            for a in product(range(r),repeat=4):
                excluded = 0
                for j in range(4):
                    excluded |= ban[j][a[j]]
                value = count-bin(excluded).count('1')
                assert (Q(value,r**4)==H) == (a in rows)
                if a not in rows:
                    hist[value] += 1
        assert sum(hist.values())==5*(r**4-r)
        assert max(hist)=={2:0,4:25,6:243}[r] and max(hist)<H*r**4
        if r>=4:
            g = H-Q(max(hist),r**4)
            eta = g/(9*(1+6*r**3))
            assert (120*r**3+18*r**4)*eta<1 and 54*r**4*eta<1
            assert 8*g/9<g and 6*r**3*eta+eta==g/9
            occurrences = Counter()
            for v in range(5):
                for a,b in combinations([i for i in range(5) if i!=v],2):
                    for w in set(range(5))-{v,a,b}:
                        occurrences[a-int(a>v),b-int(b>v)] += 1
            assert occurrences=={ab:10 for ab in combinations(range(4),2)}
            assert Q(4,10)*30/2==6
            assert eta=={4:Q(1,147840),6:Q(1,840456)}[r]
            print('r=%d: certified marginal radius %s' % (r,eta))
        print('k=5 r=%d: H=%s, %d weighted permutation cases, max new conditional %s' %
              (r,H,num,Q(max(hist),r**4)))
