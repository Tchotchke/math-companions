"""Exact identities for the deficit bound and scalar constructions."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise SystemExit("Assertions must be enabled")

# Clear the denominators pqA in the two-block identity. Check the four
# linear coefficients by interpolation in p (degrees at most five).
for t in range(1, 7):
    p = Q(t, 7)
    q = 1-p
    A = p*p+q*q
    for x, y, a, b in product((0, 1), repeat=4):
        z = p*(x-p*a)/q+q*(y-q*b)/p
        M = (p*p*x+q*q*y)/A
        assert z-M == (A-p*q)/A*(p*x/q+q*y/p)-p*p*a/q-q*q*b/p
    assert A-p*q == p**3+q**3
    assert 2*A == 1+(p-q)**2 and 4*p*q == 1-(p-q)**2
    assert 4*(p**3+q**3) == 1+3*(p-q)**2
assert Q(1, 2)*Q(1, 4)**2/(2*Q(1, 4)) == Q(1, 16)

# Pair comparisons contribute 3-(j-1) at block j. The singleton comparison
# contributes j-8, and the total positive multiplier of the maximum is 28.
for j in (1, 8):  # affine identity
    assert 3-(j-1)+(j-8) == -4
assert sum(8-j for j in range(1, 8)) == 4*7

# On seven blocks compare every ordered tensor entry with the third
# central moment, then compare the first and second derivatives.
def entry(i, j, k):
    return (0, 1, -Q(1, 6), Q(1, 15))[len({i, j, k})]


def centered(i, j):
    return int(i == j)-Q(1, 7)


v = range(7)
for i, j in product(v, repeat=2):
    assert sum(entry(i, j, k) for k in v) == 0
    assert 6*entry(i, i, j)*Q(30, 49) == Q(30, 7)*centered(i, j)
    for k in v:
        z = sum(centered(l, i)*centered(l, j)*centered(l, k) for l in v)
        assert entry(i, j, k) == Q(49, 30)*z
        assert z == centered(i, j)*centered(i, k) - centered(j, k)/7
values = [sum(entry(*t) for t in product(range(s), repeat=3)) for s in range(8)]
assert values == [0, 1, 1, Q(2, 5), -Q(2, 5), -1, -1, 0]
assert all(x == Q(s*(7-s)*(7-2*s), 30) for s, x in enumerate(values))

# Equal blocks. The row sums have degree at most two after multiplication
# by (K-1)(K-2). The final identity bounds the distinct entry for K>=4.
for K in range(3, 7):
    mixed = -Q(1, K-1)
    distinct = Q(2, (K-1)*(K-2))
    assert 1+(K-1)*mixed == 2*mixed+(K-2)*distinct == 0
    assert (K-1)*(K-2)-6 == (K-4)*(K+1)

# The extra block has relative weight k. Compare ordered coefficients of
# 2 sum_i (w_i-x)^3 - (sum_i (w_i-x))^3, with x at index zero.
# For each equality pattern, the coefficients are cubic or lower in k.
for k in range(2, 7):
    def shift(i, j):
        return int(j == i)-int(j == 0)

    def column(j):
        return -k if j == 0 else 1

    def coefficient(a, b, c):
        i, j, l = sorted((a, b, c))
        if i > 0:
            return 2*int(i == l)-1
        if j > 0:
            return k-2*int(j == l)
        return 2-k*k if l > 0 else k**3-2*k

    for a, b in product(range(k+1), repeat=2):
        assert sum(coefficient(a, b, c) for c in range(k+1)) == 0
        for c in range(k+1):
            z = 2*sum(shift(i, a)*shift(i, b)*shift(i, c) for i in range(1, k+1))
            assert coefficient(a, b, c) == z-column(a)*column(b)*column(c)
            assert abs(coefficient(a, b, c)) <= k**((a == 0)+(b == 0)+(c == 0))
    assert k**3-2*k-2*k == k*(k-2)*(k+2)

print("Two-block variance, factor seven, sharpness tensor and tail identities verified")
