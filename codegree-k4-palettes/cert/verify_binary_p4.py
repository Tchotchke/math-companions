"""Exhaustive four-part check for the two marked edges ab, cd.

Coordinates are ab, ac, ad, bc, bd, cd. A cube is a tuple of indices in
the lexicographically ordered list of binary words of length three.
Everything is derived here from the rectangle and doubled-vertex tests.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Assertions are required")

BITS = (0, 1)
ARCS = [tuple(p for i, p in enumerate(product(BITS, repeat=2)) if m & (1 << i))
        for m in range(16)]
POINTS = tuple(product(BITS, repeat=3))
EDGES = tuple(combinations(range(4), 2))
FACES = tuple(tuple(EDGES.index(e) for e in combinations(f, 2))
              for f in combinations(range(4), 3))
WORDS = tuple(product(BITS, repeat=6))
PROJECTIONS = tuple(tuple(POINTS.index(tuple(w[i] for i in f)) for f in FACES)
                    for w in WORDS)


def compatible(a, b):
    # A row pair from a must have at least one column absent from b.
    return all((x, z) not in ARCS[b] or (y, w) not in ARCS[b]
               for x, y in ARCS[a] for z, w in ARCS[a])


def kind(edge):
    return tuple(len(ARCS[m]) - 2 for m in edge)


PAIRS = tuple(p for p in product(range(16), repeat=2) if compatible(*p))
BY_TYPE = defaultdict(list)
for pair in PAIRS:
    BY_TYPE[kind(pair)].append(pair)
MARKS = BY_TYPE[1, 0]  # Star first, independently at both matching edges.


@lru_cache(None)
def conflicts(left, right, fixed):
    """Adjacency lists on the eight cube points, including forbidden loops."""
    i, j = (u for u in range(3) if u != fixed)
    graph = [0] * 8
    for u, p in enumerate(POINTS):
        for v, q in enumerate(POINTS):
            if (p[fixed] == q[fixed] and (p[i], q[i]) in ARCS[left]
                    and (p[j], q[j]) in ARCS[right]):
                graph[u] |= 1 << v
                graph[v] |= 1 << u
    return tuple(graph)


@lru_cache(None)
def largest_sets(graph):
    # Branch on omitting or including the first available point. Keep all ties.
    def visit(available):
        if not available:
            return [()]
        bit = available & -available
        i = bit.bit_length() - 1
        rest = available ^ bit
        omit = visit(rest)
        if graph[i] & bit:
            return omit
        take = [(i,) + s for s in visit(rest & ~graph[i])]
        if len(take[0]) == len(omit[0]):
            return take + omit
        return take if len(take[0]) > len(omit[0]) else omit

    return visit(255)


def cubes(e, x, y):
    # Edges of the ordered face are 01, 02, 12. Double each vertex in turn.
    rows = zip(conflicts(e[0], x[0], 2), conflicts(e[1], y[0], 1),
               conflicts(x[1], y[1], 0))
    return largest_sets(tuple(a | b | c for a, b, c in rows))


def losses(face, n):
    # One term per mark, in the same edge order as the face.
    (a, b), (c, d), (e, f) = map(kind, face)
    return tuple(v for h, v in ((a+b, 4-n-c-e), (c+d, 4-n-a-f), (e+f, 4-n-b-d))
                 if h > 0)


def triangle_table():
    assert len(PAIRS) == 113 and len(BY_TYPE) == 17
    assert {t for t in BY_TYPE if sum(t) > 0} == {(1, 0), (0, 1)}
    assert set(MARKS) == {(7, 10), (7, 12), (14, 3), (14, 5)}
    lower = {}
    single = 0
    for e, x, y in product(MARKS, PAIRS, PAIRS):
        face = (e, x, y)
        terms = losses(face, len(cubes(*face)[0]))
        k = kind(x), kind(y)
        lower[k] = min(lower.get(k, 10), terms[0])
        if len(terms) > 1:
            assert sum(terms) >= 0
            if min(terms) < 0:
                assert len(terms) == 2 and min(terms) == -1 and max(terms) >= 3
        elif terms[0] < 0:
            assert terms == (-1,)
            assert any(u in (7, 14) and len(ARCS[v]) <= 1 for u, v in (x, y))
            single += 1
    assert single == 64 and len(lower) == 17**2
    print("PASS triangle losses, 64 negative single-mark profiles with star first")
    return lower


def completions(faces):
    # Enumerate all 64 words, even if an earlier one already completes a tetrahedron.
    return [w for w, p in zip(WORDS, PROJECTIONS)
            if all(v in cube for v, cube in zip(p, faces))]


def four_faces(edges):
    return [tuple(edges[i] for i in face) for face in FACES]


def matching():
    lower = triangle_table()
    patterns = expanded = negative = tested = survivors = 0
    surviving_patterns = set()
    for block in product(BY_TYPE, repeat=4):
        a, b, c, d = block
        bound = (lower[a, c], lower[b, d], lower[a[::-1], b[::-1]],
                 lower[c[::-1], d[::-1]])
        if sum(bound) >= 0:
            continue
        assert sorted(bound) == [-1, 0, 0, 0]
        patterns += 1
        for edges in product(MARKS, *(BY_TYPE[t] for t in block), MARKS):
            expanded += 1
            faces = four_faces(edges)
            choices = [cubes(*face) for face in faces]
            terms = [losses(face, len(cs[0])) for face, cs in zip(faces, choices)]
            # On abc, abd the matching edge is first. On acd, bcd it is last.
            local = tuple(v[0 if i < 2 else -1] for i, v in enumerate(terms))
            assert all(x >= y for x, y in zip(local, bound))
            if sum(local) >= 0:
                continue
            assert local == bound  # shrinking any face loses strict negativity
            negative += 1
            for face_tuple in product(*choices):
                tested += 1
                if completions(face_tuple):
                    continue
                survivors += 1
                surviving_patterns.add(block)
                cross = edges[1:5]
                assert sum(sum(t) > 0 for t in block) == 1
                assert sum(sorted(p) == [0, 15] for p in cross) == 2
                assert cross.count((0, 0)) == 1
                # These charged triangles contain a matching edge and an extra mark.
                assert any(len(v) == 2 and z == -1 and sum(v) >= 2
                           for z, v in zip(local, terms))
                assert sum(sum(v) for v in terms if len(v) > 1) >= 2
    print("Counts (patterns, expansions, negative, cube tuples, survivors, types):",
          patterns, expanded, negative, tested, survivors, len(surviving_patterns))
    assert (patterns, expanded, negative) == (52, 6656, 2304)
    assert (tested, survivors, len(surviving_patterns)) == (2560, 640, 12)
    print("PASS induced path and at least two units of multi-mark loss per negative pair")


def witness():
    mark, full, empty, flat = (7, 10), (15, 0), (0, 0), (6, 10)
    thin, back = (7, 0), full[::-1]
    edges = (mark, thin, empty, full, back, mark)
    assert all(p in PAIRS for p in edges)
    choices = [cubes(*face) for face in four_faces(edges)]
    assert all(len(cs) == 1 for cs in choices)
    best = [cs[0] for cs in choices]
    assert tuple(map(len, best)) == (2, 8, 8, 4)
    assert tuple(sum(1 << v for v in cube) for cube in best) == (12, 255, 255, 85)
    good = completions(best)
    assert len(good) == 8 and (0, 1, 0, 0, 0, 0) in good

    # Third blocks for the A and B1 marks, grouped by the two incident masks.
    # The two ordinary intergroup orientations have zero loss separately.
    def slack(rows):
        assert sum(w for w, _, _ in rows) == 65875
        total = 0
        for w, x, y in rows:
            n = len(cubes(mark, x, y)[0])
            if x == mark and y == flat:  # third point in the same P interval
                assert len(cubes(mark, x, flat[::-1])[0]) == n
            total += w * losses((mark, x, y), n)[0]
        return -total

    ab = slack([(900, empty, mark[::-1]), (20899, mark, flat),
                (200, thin, full), (4197, empty, back), (75, back, flat),
                (21801, back, full), (17803, full, back)])
    cd = slack([(200, empty, mark[::-1]), (4197, mark, flat),
                (900, thin[::-1], empty), (75, flat, flat),
                (30702, back, full), (29801, full, back)])
    assert (ab, cd) == (50, 0)
    assert min(200, 4197) == 200 > ab
    print("PASS four blocks, 8/64 completions including 010000, slack 50 and 0, cost >= 200")


if __name__ == "__main__":
    matching()
    witness()
