"""Exact checks for Sections 9-11, independent of the other companion files.

Adapted from the external reviews' check_stars.py and revision_checks.py.
Use Python 3.9+ with assertions enabled.
Polynomial lists are in increasing powers. All divisions are exact.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, factorial, gcd, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def exact(a, b):
    q, r = divmod(a, b)
    assert r == 0
    return q


def moments(k, t):
    # For F = A^(t/2), compare coefficients in A F' = t exp(z) F.
    f = [1]
    for n in range(k):
        rhs = t * sum(comb(n, i) * f[i] for i in range(n + 1))
        f.append(rhs - 2 * sum(comb(n, i) * f[i + 1] for i in range(n)))
    return f


def data(k, t):
    assert t > 0
    f = moments(k, t)
    num = [f[k]] + [3 * j * comb(k, j) * f[k-j] for j in range(1, k+1)]
    p = [exact(t*(j+1)*num[j+1] - 3*(k-j)*num[j], 3*k*t) for j in range(k)]
    return num, p


def sign_counts(k, r, signs):
    """Count words by triple occupancy using the original pair tests."""
    shifts = [0]
    for sign in signs:
        shifts.append(shifts[-1] + sign)

    def rotate(x, steps):
        if x < 3:
            return (x + steps) % 3
        return 3 + ((x - 3) ^ (steps % 2))

    # A letter x at i rules out p^(a_{j-1}-a_i)(x) at each future j.
    # Cache suffixes with identical sets of available letters.
    @lru_cache(None)
    def visit(available):
        if not available:
            return (1,)
        i = k - len(available)
        count = [0] * (len(available) + 1)
        for x in range(r):
            if available[0] & (1 << x):
                future = tuple(mask & ~(1 << rotate(x, shifts[j-1] - shifts[i]))
                               for j, mask in enumerate(available[1:], i+1))
                for n, ways in enumerate(visit(future)):
                    count[n + (x < 3)] += ways
        return tuple(count)

    result = visit(((1 << r) - 1,) * k)
    visit.cache_clear()
    return list(result)


def check_palettes():
    total = 0
    for k in range(4, 9):
        orbits = set()
        for tail in product((1, -1), repeat=k-3):
            s = (1,) + tail
            reverse = tuple(s[-1] * x for x in reversed(s))
            orbits.add(min(s, reverse))
            for r in (5, 7):
                assert sign_counts(k, r, s) == data(k, r-3)[0]
                total += 1
        assert len(orbits) == 2**(k-4) + 2**((k-4)//2)
    assert total == 124
    print("124 sign palettes counted by triple occupancy, reversal orbits checked")


def check_maximum():
    for k in range(4, 35):
        d = k - 1
        for t in range(2, 66, 2):
            _, p = data(k, t)
            assert p[0] > 0 and p[-1] < 0 and all(c <= 0 for c in p[2:])
            f = moments(d, t-2)
            # d! [z^d] A^(t/2-1) exp(z) ((2-z) exp(z) - 2 - z).
            coeff = sum(comb(d, m) * (2-m) *
                        sum(comb(d-m, i) * f[i] for i in range(d-m+1))
                        for m in range(3, d+1))
            assert sum(p) == coeff < 0
    half = sum(Fraction(c, 2**i) for i, c in enumerate(data(8, 2)[1]))
    assert half == Fraction(-865, 128)
    print("Coefficient signs and P(1) checked on 992 examples, P_{8,2}(1/2) =", half)


def multiply(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    return result


def check_quartic():
    # C has integral polynomial coefficients in t. The four even classes
    # modulo 8 suffice for the displayed congruences, hence also for 32 mod 64.
    for t in (2, 4, 6, 8):
        c = [0] * 5
        for i, coefficient in enumerate(data(5, t)[1]):
            term = [coefficient]
            for j in range(4):
                term = multiply(term, [1, t] if j < i else [1, -3])
            c = [a + b for a, b in zip(c, term)]
        _, c1, c2, c3, c4 = c
        assert (c1 % 8, c2 % 2, c3 % 8, c4 % 2) == (4, 0, 0, 1)
        assert (8*c4**2*c1 - 4*c4*c3*c2 + c3**3) % 64 == 32
    print("Quartic center obstruction 32 mod 64 in all four even classes mod 8")


def remainder2(a, b):
    # Bit i is the coefficient of X^i over F_2.
    assert b
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def gcd2(a, b):
    while b:
        a, b = b, remainder2(a, b)
    return a


def check_odd_degrees():
    for d, mask in ((3, 0xB), (7, 0xAB), (9, 0x203), (15, 0xAAAB)):
        f = 1 + sum((comb(d-1, j) % 2) << (j+1) for j in range(d))
        assert f == mask
        x = 2
        for _ in range(d//2):
            square = sum(((x >> i) & 1) << (2*i) for i in range(x.bit_length()))
            x = remainder2(square, f)
            assert gcd2(x ^ 2, f) == 1  # gcd(X^(2^i) - X, f)
        assert gcd(d+1, 2**d-1) == 1
        print(f"d={d}: {f:#x} irreducible mod 2, power map bijective")


def binomial_data(d, t):
    """Build N and P from (2 exp(z) - 1)^(t/2) without the moment recurrence."""
    assert t > 0 and t % 2 == 0
    k, pairs = d + 1, t // 2
    weights = [(-1)**(pairs-j) * comb(pairs, j) * 2**j for j in range(pairs+1)]
    f = [sum(w * j**n for j, w in enumerate(weights)) for n in range(k+1)]
    assert f[:2] == [1, t]
    num = [f[k]] + [3*j*comb(k, j)*f[k-j] for j in range(1, k+1)]
    # Coefficient formula from the proof of uniqueness of the positive root.
    p = [f[d] - exact(f[k], t)]
    for j in range(1, d+1):
        p.append(comb(d, j) * ((j+1)*f[d-j] - 3*j*exact(f[k-j], t)))
    assert p[-1] == 1 - 2*d and (num, p) == data(k, t)
    return num, p


def remainder(poly, h, modulus):
    """Remainder modulo a monic integer lift h, then reduce coefficients."""
    assert h[-1] == 1
    a = list(poly)
    while len(a) >= len(h):
        lead = a.pop()
        start = len(a) - len(h) + 1
        for j, c in enumerate(h[:-1]):
            a[start+j] -= lead*c
    return tuple(c % modulus for c in a)


def factor_row(poly, prime, row):
    # Each entry gives the monic lift, multiplicity and remainder mod prime^2.
    assert poly[-1] % prime == 1
    factors = [1]
    for h, exponent, expected in row:
        if len(h) == 3:
            assert all((h[0] + h[1]*x + x*x) % prime for x in range(prime))
        for _ in range(exponent):
            factors = multiply(factors, h)
        assert remainder(poly, h, prime**2) == expected and any(expected)
    assert [c % prime for c in factors] == [c % prime for c in poly]


def check_factor_tables():
    # For each odd prime p, the positive even t through 2*p^2 cover all
    # residues mod p^2 once. P has integer polynomial coefficients in t.
    at_minus_one = (5, 7, 1, 3, 3, 3, 4, 7, 1, 1, 7)
    for t in range(2, 2*121+1, 2):
        _, p = binomial_data(11, t)
        factor_row(p, 11, [([1, 1], 11, (11*at_minus_one[t % 11],))])
    print("d=11: shifted Eisenstein test in all 121 classes mod 121")

    rows = [
        [([2, 0, 1], 5, (15, 10))],
        [([-1, 2, 1], 5, (20, 5))],
        [([1, -1, 1], 5, (15, 10))],
        [([2, 1], 5, (10,)), ([-1, 1], 5, (15,))],
        [([0, 1], 5, (20,)), ([-2, 1], 5, (5,))],
    ]
    for t in range(2, 2*25+1, 2):
        _, p = binomial_data(10, t)
        factor_row(p, 5, rows[t % 5])
    h = [1]*5
    # Exclude both linear divisors and the only irreducible binary quadratic.
    for divisor in ([0, 1], [1, 1], [1, 1, 1]):
        assert any(remainder(h, divisor, 2))
    factors = multiply([1, 1], h)
    assert [c % 2 for c in multiply(factors, factors)] == [1] + [0]*9 + [1]
    for t, expected in ((4, (0, 0, 0, 2)), (2, (0, 0, 2, 0))):
        _, p = binomial_data(10, t)
        assert [c % 2 for c in p] == [1] + [0]*9 + [1]
        assert remainder(p, h, 4) == expected and sum(p) % 4 == 0
    print("d=10: all 25 classes mod 25 and both even classes mod 4")

    for t in range(2, 2*9+1, 2):
        _, p = binomial_data(6, t)
        if t % 3 == 0:
            factor_row(p, 3, [([0, 1], 6, (6,))])
        elif t % 3 == 1:
            factor_row(p, 3, [([-1, -1, 1], 3, (6, 3))])
        else:
            # At x = 1+y only the linear coefficient is needed mod 9.
            shifted = [sum(comb(i, j)*p[i] for i in range(j, 7)) for j in range(7)]
            assert [c % 3 for c in shifted] == [0]*6 + [1]
            assert shifted[1] % 9 == 3
    print("d=6: all 9 classes mod 9, rational roots remain open at t = 2 mod 3")


def full_rank(num, p, t, prime):
    """Reduce N^i D^(d-1-i) modulo P over a prime field and test independence."""
    d = len(p) - 1
    den = [comb(d+1, j) * 3**j * t**(d+1-j) for j in range(d+2)]
    inverse = pow(p[-1], -1, prime)
    h = [(c*inverse) % prime for c in p]
    basis = {}
    for i in range(d):
        row = [1]
        for j in range(d-1):
            row = remainder(multiply(row, num if j < i else den), h, prime)
        for j in range(d):
            if not row[j]:
                continue
            if j not in basis:
                scale = pow(row[j], -1, prime)
                basis[j] = [(c*scale) % prime for c in row]
                break
            row = [(a - row[j]*b) % prime for a, b in zip(row, basis[j])]
        else:
            return False
    return True


def check_modular_ranks():
    prime = 1009
    assert all(prime % j for j in range(2, isqrt(prime)+1))
    total = 0
    for d in (6, 8, 10, 11, 16, 32):
        ts = range(2, 33, 2) if d <= 16 else (2, 4, 6, 24)
        for t in ts:
            num, p = binomial_data(d, t)
            assert full_rank(num, p, t, prime), (d, t)
            total += 1
        print(f"d={d}: full critical-value rank mod {prime} on {len(ts)} samples")
    assert total == 84


def determinant(matrix):
    """Fraction-free elimination on a square integer matrix."""
    n = len(matrix)
    assert all(len(row) == n for row in matrix)
    sign = previous = 1
    for j in range(n-1):
        pivot = next((i for i in range(j, n) if matrix[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            sign = -sign
            matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        top = matrix[j]
        for row in matrix[j+1:]:
            for i in range(j+1, n):
                row[i] = exact(row[i]*top[j] - row[j]*top[i], previous)
            row[j] = 0
        previous = top[j]
    return sign * matrix[-1][-1]


def value_determinant(k, t):
    # Y = w*x gives a monic equation -w^(d-1) P(t,Y/w).
    # Scale N,D by w^k and reduce after each multiplication.
    num, p = data(k, t)
    d = k - 1
    w = 2*d - 1
    assert p[d] == -w
    lower = [-p[j] * w**(d-1-j) for j in range(d)]
    top = [c * w**(k-j) for j, c in enumerate(num)]
    bottom = [comb(k, j) * (w*t)**(k-j) * 3**j for j in range(k+1)]
    rows = []
    for i in range(d):
        row = [1]
        for j in range(d-1):
            row = multiply(row, top if j < i else bottom)
            while len(row) > d:
                lead = row.pop()
                for h, c in enumerate(lower):
                    row[len(row)-d+h] -= lead*c
        rows.append(row)
    # Relative to Section 9 the column for Y^j has factor w^(d-1-j).
    return exact(determinant(rows), w**comb(d, 2))


def check_shifted(k, shift, degree, earlier):
    # Interpolate J_k(shift + v) directly in the falling factorial basis.
    d = k - 1
    bound = d*k*(d-1)
    values = [value_determinant(k, shift+i) for i in range(bound+1)]
    coeff = [0] * (bound+1)
    basis = [1]
    for i in range(bound+1):
        scale = exact(values[0], factorial(i))
        for j, c in enumerate(basis):
            coeff[j] += scale*c
        basis = multiply(basis, [-i, 1])
        values = [b-a for a, b in zip(values, values[1:])]
    assert all(c < 0 for c in coeff[:degree+1]) and not any(coeff[degree+1:])
    small = [value_determinant(k, t) for t in range(2, shift, 2)]
    assert all(small) and ''.join('+' if v > 0 else '-' for v in small) == earlier
    print(f"k={k}: J(v+{shift}) has {degree+1} negative coefficients, earlier signs {earlier}")


def v2(n):
    assert n
    return (n & -n).bit_length() - 1


def check_powers_of_two():
    for d in (4, 8, 16, 32):
        for t in range(1, 65):
            _, p = data(d+1, t)
            assert sum(p) % 4 == 2 and p[0] % 2 and p[-1] % 2
            assert all(c % 2 == 0 for c in p[1:-1])
    print("Shifted Eisenstein checks passed on 256 examples")
    for d, offset in ((4, 10), (8, 65), (16, 320)):
        values = []
        for t in (2, 4, 6, 24):
            val = v2(value_determinant(d+1, t))
            assert val == comb(d, 2)*v2(t) + offset
            values.append(val)
        print(f"d={d}: v2(J) at t=2,4,6,24 =", values)


if __name__ == "__main__":
    check_palettes()
    check_maximum()
    check_quartic()
    check_odd_degrees()
    check_factor_tables()
    check_modular_ranks()
    check_shifted(5, 14, 54, "--++++")
    check_shifted(6, 6, 110, "-+")
    check_powers_of_two()
    print("Extension checks PASS")
