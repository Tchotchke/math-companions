from itertools import product

g = [ 10,  2, 15,  8,  6,-16,  4, -7,-10,-20,  2,-12,-18,-35, -1,-19,
      15, 14, 18, 12, -4, -6,  6, -3, -4, -8, 10, -4, -5,-21,  2,-10,
      18,  3, 14,  7,  4,-13,  7, -2,  2,-16, 11,-10, -8,-40, 14,-10,
      20, 12, 28, 21,  9,-11, 20,  3, 11,-15, 15,  0, -3,-17, 11, -4]
h = [ 14, -4, -2,-11, 15, -7, -6,-18, 16, 12,  5,  1, 23, -1,  2,  0,
      14, -3,  3,-18, 18,  9, 13,  6, 18, 11, 19,  7, 29,  9, 18, 10,
      -2,-24,-10,-20, -7,-16, -6,-17, -2, -8, -2, -2, -5,-13,  0,-10,
       0,-12, -6,-25,  9, -2,  3, -7, 15,  0,  8, -2,  7,  6,  9,  2]
L = [  0,  0,  0,  0, 18, 27, 15, 24,  0,  0,  0,  0, 20, 27, 15, 16,
       0,  0,  0,  0, 18, 22, 18, 30,  0,  0,  0,  0, 20, 19, 23, 20,
       0,  0,  0,  0, 14, 24, 16, 20,  0,  0,  0,  0,  6, 11,  5, 10,
       0,  0,  0,  0, 18, 23, 18, 23,  0,  0,  0,  0, 19, 24, 11, 18]
R = [  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,
       7,  2,  4,  3, 10, 10, 10,  7,  7,  8,  6,  2,  9,  8, 12, 10,
       0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,
       0,  6,  3,  5,  2,  9,  8, 11,  3,  6,  5,  4, 10,  8,  6,  9]

for m in range(64):
    if min(L[m], R[m]) < 0 or (L[m] and not m&4) or (R[m] and not m&16):
        raise ValueError(m)
def flip(m):
    return 2*(m&21) + (m&42)//2
def rev(m):
    return flip(4*(m&3) + (m&12)//4 + (m&48))
def mass(m):
    return (0,3,3,4)[m&3]
def score(a,b,c):
    I = int(bool((a&1) and (c&4) and (b&16)))
    return (1600*(3*I-1) + 4*g[a]*g[b] + 6*h[a]*h[b]
            + 3*(2-mass(c>>2))*L[a]*L[b] + 3*(2-mass(c))*R[a]*R[b]
            + 12*(1-2*((c>>4)&1))*L[a]*R[b])
def total(a,b,c):
    x,y,z = flip(a),flip(b),flip(c)
    triples = [(a,b,c),(b,a,z),(x,c,b),(c,x,y),(y,z,a),(z,y,x)]
    return sum(score(i,j,k) + score(rev(i),rev(j),rev(k))
               for i,j,k in triples)

M = [48,47,31]
good = {(M[s],M[t],M[(t-s)%3]) for s,t in product(range(3), repeat=2)}
zeros, other = 0, -10**9
for p in product(range(64), repeat=3):
    v = total(*p)
    if p in good:
        if v != 0: raise ValueError(p,v)
        zeros += 1
    else:
        if v > -216: raise ValueError(p,v)
        other = max(other,v)
print(64**3, zeros, other)  # 262144 9 -216
