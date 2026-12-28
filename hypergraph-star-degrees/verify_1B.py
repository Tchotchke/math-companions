"""Exact certificates for the star polynomials and palette comparisons.

Default: python3 -IB verify_1B.py
To evaluate just a universal power-of-two cutoff: append --cutoff K.
All vectors are in increasing powers. No floating point or solvers.
"""
import sys
import runpy
from math import comb, factorial
from pathlib import Path

if not __debug__:
    sys.exit("Assertions must be enabled")
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
import verify_0B as gate

# Independent symbolic polynomial construction. A row stores a polynomial in t.
def add(a, b):
    c = [0]*max(len(a), len(b))
    for f in a, b:
        for i, x in enumerate(f):
            c[i] += x
    while len(c) > 1 and not c[-1]:
        c.pop()
    return c


def scale(a, m):
    return [m*x for x in a]


def moments(k):
    # Stirling transform, building t(t-2)... independently of gate.F.
    basis = [[1]]
    S = [1]
    F = [[1]]
    for j in range(1, k+1):
        basis.append(gate.mul(basis[-1], [-2*(j-1), 1]))
        S = [0] + [S[i-1] + i*S[i] for i in range(1, j)] + [1]
        r = [0]
        for m, p in zip(S, basis):
            r = add(r, scale(p, m))
        assert r[0] == 0 and r[-1] == 1 and len(r) == j+1
        F.append(r)
    return F


def polynomials(k):
    assert k >= 4
    F = moments(k)
    N = [F[k]] + [scale(F[k-j], 3*j*comb(k, j)) for j in range(1, k+1)]
    D = [[0]*(k-j)+[comb(k, j)*3**j] for j in range(k+1)]
    P = []
    for j in range(k):
        row = add([0]+scale(N[j+1], j+1), scale(N[j], -3*(k-j)))
        assert row[0] == 0 and all(v % (3*k) == 0 for v in row)
        P.append([v//(3*k) for v in row[1:]])
    n = k-1
    b = 2*n-1
    assert len(P[0]) == n and P[0][-1] == n and P[n] == [-b]
    for j in range(1, n+1):
        assert len(P[j]) == n-j+1
        assert P[j][-1] == comb(n-1, j)-b*comb(n-1, j-1) < 0
    if k in gate.P:
        assert P == gate.P[k]
    return P, N, D


def norm(rows):
    return sum(abs(c) for row in rows for c in row)


def heights(k, P, N, D):
    n = k-1
    b = 2*n-1
    # Q = -b^(n-1) h^n P(1/h,Y/(bh)), collected in Y.
    Q = [[0]*(n-j+1) for j in range(n+1)]
    for j, row in enumerate(P):
        for i, c in enumerate(row):
            q, r = divmod(-c*b**(n-1), b**j)
            assert not r
            Q[j][n-i-j] = q
    assert Q[n] == [1] and Q[0][:2] == [0, -n*b**(n-1)]
    A = max(2, norm(P), norm(Q), norm(N), norm(D))
    H = factorial(2*n-1)*(n*A)**(2*n-1)
    m = k*(n-1)
    V = factorial(n)*(A**(n-1)*(2*A)**(m-n+1))**n
    return Q, A, H, V


def bits(x):
    """Least e with 2**e >= x, for positive integers."""
    assert x > 0
    return (x-1).bit_length()


def runge_exponents(n, d, A, H):
    """Upper exponents for K^M and K(2H)^(L+1), never expanding B1."""
    assert 1 <= d < n
    M = comb(n, d)
    J = d*(M-1)**2
    L = J+d*(M-1)
    U = (J+1)*M
    c = d*(M-1)*bits(A+1)
    h = bits(H)
    e0 = c + L*(h+1) + 2*L*h
    e1 = (bits(U)+e0)*U*factorial(n)
    eK = bits(U)+e1+c
    return eK*M, eK+(L+1)*(h+1)


def cutoff(k):
    P, N, D = polynomials(k)
    _, A, H, V = heights(k, P, N, D)
    n = k-1
    e = max(max(runge_exponents(n, d, A, H)) for d in range(1, n))
    # T_irr <= 2+2^e. T <= 4+max(2^e,V,A).
    E = 1+max(2, e, bits(V), bits(A))
    return E


def det(rows):
    # Fraction-free Bareiss elimination with row pivoting.
    a = [list(row) for row in rows]
    n = len(a)
    assert n and all(len(row) == n for row in a)
    sign = prev = 1
    for j in range(n-1):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            sign = -sign
            a[j], a[pivot] = a[pivot], a[j]
        for i in range(j+1, n):
            for l in range(j+1, n):
                a[i][l], r = divmod(a[i][l]*a[j][j]-a[i][j]*a[j][l], prev)
                assert r == 0
            a[i][j] = 0
        prev = a[j][j]
    return sign*a[-1][-1]


def resultant(f, g):
    m, n = len(f)-1, len(g)-1
    def rows(v, d):
        return [[0]*j+v[::-1]+[0]*(d-1-j) for j in range(d)]
    return det(rows(f, n)+rows(g, m))


def discriminant(Q):
    n = len(Q)-1
    def at(h):
        f = [gate.val(row, h) for row in Q]
        return (-1)**(n*(n-1)//2)*resultant(f, [i*f[i] for i in range(1, n+1)])
    # Each of the 2n-1 Sylvester rows has h-degree at most n.
    return gate.coeffs(n*(2*n-1), at)


def value_det(P, t, collapse=False):
    n = len(P)-1
    k, b = n+1, 2*n-1
    f = [gate.val(row, t) for row in P]
    assert f[-1] == -b
    D = [comb(k, i)*3**i*t**(k-i) for i in range(k+1)]
    N = D if collapse else gate.numerator(k, t)
    rows = []
    for i in range(n):
        v = [1]
        for l in range(n-1):
            v = gate.mul(v, N if l < i else D)
        assert len(v) == k*(n-1)+1
        while len(v) > n:
            c = v.pop()
            v = scale(v, b)
            for j in range(n):
                v[len(v)-n+j] += c*f[j]
        rows.append(v)
    return det(rows)


def value_poly(P):
    n = len(P)-1
    f = lambda t: value_det(P, t)
    a = gate.coeffs(n*(n+1)*(n-1), f)
    while a and not a[-1]:
        a.pop()
    for t in (-17, 1019):
        assert gate.val(a, t) == f(t)
    return a


def cubic_pilot():
    """A small exact auxiliary for each possible subset size when n=3."""
    from fractions import Fraction
    P, N, D = polynomials(4)
    Q, _, H, _ = heights(4, P, N, D)
    q0, q1, q2, _ = Q
    delta = discriminant(Q)[0]
    # For d=2 use J=3, L=7. Work in Q[h]/(h^8).
    def mul(a, b):
        return gate.mul(a, b)[:8]

    def zero(a):
        return not any(a[:8])

    s = [0]
    for i in range(1, 8):
        s.append(0)
        current = add(q0, mul(s, add(q1, mul(s, add(q2, s)))))
        s[i] = -Fraction((current+[0]*8)[i], q1[0])
        assert (delta**(2*i-1)*s[i]).denominator == 1
    a = add(q2, s)
    b = add(q1, mul(s, a))
    assert zero(add(q0, mul(s, b)))  # Q=(Y-s)(Y^2+aY+b)
    assert s[:2] == [0, 5] and s[2] == 0  # R1(w)=w-5
    R = [[1875, 15000, -13875, 3375], [-70, -630, 405], [-1, 9]]

    def cancels(rows):
        # Reduce h^7 R(1/h,sY/h^2) modulo the fast quadratic.
        x, y, z = [mul([0]*(8-2*i-len(p))+p[::-1], power)
                   for i, (p, power) in enumerate(zip(rows, [[1], s, mul(s, s)]))]
        return zero(add(x, scale(mul(z, b), -1))) and zero(add(y, scale(mul(z, a), -1)))

    assert cancels(R)
    assert not cancels([[1876]+R[0][1:]]+R[1:])

    def orbit_norm(t, d):
        c, b, a = [-5**(2-i)*gate.val(row, t) for i, row in enumerate(P[:3])]
        if d == 1:
            return resultant([c, b, a, 1], [-5, 1])
        return resultant([-c*c, a*c, -b, 1], [gate.val(row, t) for row in R])

    # Norm degrees <= 3*(J+2d), also after specialization at zero.
    assert gate.coeffs(6, lambda t: orbit_norm(t, 1)) == [-25]+[0]*6
    expected = [-83574453125, 267170156250, -189943125000, 41539921875]
    assert gate.coeffs(21, lambda t: orbit_norm(t, 2)) == expected+[0]*18
    # Both witnesses have coefficients much smaller than the bound B1.
    assert max(5, norm(R)) < H
    print("k=4 Runge pilot: both subset sizes, Laurent cancellation and nonzero norms passed")


def runge_checks():
    cubic_pilot()
    assert det([[0, 1], [2, 3]]) == -2 and det([[1, 2], [2, 4]]) == 0
    assert discriminant([[0], [0], [1]])[0] == 0  # double limiting root
    results = {}
    for k in range(4, 9):
        n = k-1
        P, N, D = polynomials(k)
        Q, A, H, V = heights(k, P, N, D)
        disc = discriminant(Q)
        assert disc[0] and norm([disc]) <= H
        for d in range(1, n):
            M = comb(n, d)
            J = d*(M-1)**2
            L = J+d*(M-1)
            U = (J+1)*M
            for size in range(2, M+1):
                assert (size-1)*(J+d*(size-1)+1) < size*(J+1) <= U
            # Independent upward rounding of B0 before raising to U n!.
            B0 = (A+1)**(d*(M-1))*(2*H)**L*H**(2*L)
            z = bits(U*B0)*U*factorial(n)+bits(U*(A+1)**(d*(M-1)))
            e, f = runge_exponents(n, d, A, H)
            assert e >= z*M and f >= z+bits((2*H)**(L+1))
            if n == 3:  # also evaluate both inequalities without rounding
                K = U*(U*B0)**(U*factorial(n))*(A+1)**(d*(M-1))
                assert K**M <= 1 << e and K*(2*H)**(L+1) <= 1 << f
        E = cutoff(k)
        assert E >= 3 and max(A, V).bit_length() <= E
        results[k] = value_poly(P)
        assert 0 < norm([results[k]]) <= V
        assert not value_det(P, 10, collapse=True)
        print("k=%d A=%d disc(0)=%d deg J=%d T(k) <= 2^%d" %
              (k, A, disc[0], len(results[k])-1, E))
    return results


def translated(P, a):
    # t-polynomials of the coefficients of P(t,y+a), including zero padding.
    n = len(P)-1
    return list(zip(*(gate.shift([row[i] if i < len(row) else 0 for row in P], a)
                      for i in range(n+1))))


def quartic_test(P):
    rows = translated(P, 1)
    return (rows[0] == (2, -4, 0, 0, 0) and rows[-1] == (-7, 0, 0, 0, 0)
            and all(v % 2 == 0 for row in rows[:-1] for v in row))


def quintic_test(P):
    rows = translated(P, -1)
    if rows[-1] != (-9, 0, 0, 0, 0, 0) or any(v % 5 for row in rows[:-1] for v in row):
        return False
    mods = [[gate.val(row, a)//5 % 5 for a in range(5)] for row in rows[:2]]
    if mods != [[2, 0, 1, 1, 4], [4, 4, 4, 3, 1]]:
        return False
    mod2 = [row[0] % 2 for row in P]  # all even t
    return (mod2 == [1, 1, 0, 0, 0, 1] and all(gate.val(mod2, x) % 2 for x in range(2))
            and all(a or b for a, b in zip(*mods)))


def all_orders(results):
    for k, proof, t0, degree in [(5, quartic_test, 14, 54), (6, quintic_test, 6, 110)]:
        P = gate.P[k]
        assert proof(P)
        wrong = [row[:] for row in P]
        wrong[0][0] += 2 if k == 5 else 5
        assert not proof(wrong)
        poly = results[k]
        assert len(poly) == degree+1
        assert max(gate.shift(poly, t0)) < 0
        assert max(gate.shift(poly, t0-2)) >= 0  # reject an earlier sign certificate
        small = []
        for t in range(2, t0, 2):
            j = value_det(P, t)
            assert j == gate.val(poly, t) != 0
            small.append((t, '+' if j > 0 else '-'))
        print("k=%d irreducible for all even t >= 2; all %d coefficients of J(v+%d) negative;"
              " direct (t, sign J):" % (k, degree+1, t0), small)
    # Negative control on the dimension count: one smaller J cannot guarantee a free column.
    for d in (1, 2):
        M = 3
        J = d*(M-1)**2-1
        assert (M-1)*(J+d*(M-1)+1) == M*(J+1)


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--cutoff':
        k = int(sys.argv[2])
        if k < 4:
            sys.exit("K must be at least 4")
        print("k=%d T(k) <= 2^%d" % (k, cutoff(k)))
    elif len(sys.argv) == 1:
        all_orders(runge_checks())
        print("Checking polynomial identities and palette comparisons", flush=True)
        runpy.run_path(str(here/'verify_0B.py'), run_name='__main__')
        print("Exact replay PASS")
    else:
        sys.exit("usage: verify_1B.py [--cutoff K]")
