"""Small-order audit independent of Algorithms 1 and 2. Run with Python 3.10+."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Enable Python assertions")


def audit(moduli):
    points = list(product(*(range(d) for d in moduli)))
    index = {x: i for i, x in enumerate(points)}
    size = len(points)
    n = isqrt(size)
    assert n*n == size
    group = set(range(size))
    sub = [[index[tuple((a-b) % d for a, b, d in zip(x, y, moduli))]
            for y in points] for x in points]

    def differences(X, Y):
        return Counter(sub[x][y] for x in X for y in Y)

    # Every candidate is zero and a union of negation orbits.
    orbits = [{i, sub[0][i]} for i in range(1, size) if i <= sub[0][i]]
    def candidates(start, X):
        if len(X) == n:
            yield X
            return
        for i in range(start, len(orbits)):
            if len(X) + len(orbits[i]) <= n:
                yield from candidates(i+1, X | orbits[i])

    T = list(candidates(0, {0}))
    inner = [differences(X-{0}, X-{0}) for X in T]
    full = [differences(X, X) for X in T]
    closed = [set(D) <= X for X, D in zip(T, full)]
    # Count translations directly, independently of the overlap test.
    periods = [{h for h in X - {0} if {sub[x][h] for x in X} == X} for X in T]
    binary = all(d == 2 for d in moduli)
    if binary:
        # The lexicographic indices of binary points add by XOR.
        quadruples = [sum((a ^ b ^ c ^ d) == 0 for a,b,c,d in combinations(X, 4)) for X in T]
        for D, C in zip(full, quadruples):
            assert sum(v*v for v in D.values()) == 3*n*n-2*n+24*C
    partners = [set() for _ in T]
    for i, j in combinations(range(len(T)), 2):
        tiles = len(differences(T[i], T[j])) == size
        assert tiles == (set(full[i]).intersection(full[j]) == {0})
        if tiles:
            partners[i].add(j)
            for a in (i,j):
                L = sum(v for g,v in full[a].items() if g not in T[a])
                assert all(d*(n-d) <= L for d in full[a].values())
    counts = Counter()
    def visit(indices, possible):
        for i in sorted(possible):
            family = indices + (i,)
            if len(family) >= 2:
                m = len(family)
                counts[m] += 1
                S = set().union(*(T[j] for j in family)) - {0}
                U = group - S - {0}
                I = sum((inner[j] for j in family), Counter())
                # Section 8.1, also when U is empty.  Fitting the inner
                # mean alone already gives the claimed lower bound.
                P = sum(len(periods[j]) for j in family)
                shifts = set().union(*(periods[j] for j in family))
                assert len(shifts) == P and shifts <= S
                assert all(I[h] == n-2 for h in shifts)
                loss = sum(v for j in family for g,v in full[j].items() if g not in T[j])
                mean = Fraction(sum(I[g] for g in S), len(S))
                assert n-2-mean == Fraction(loss, m*(n-1))
                assert sum((I[g]-mean)**2 for g in S) >= P*(n-2-mean)**2
                if all(periods[i] or periods[j] for i,j in combinations(family, 2)):
                    assert P >= m-1
                E = differences(S, S)
                for g in S | U:
                    assert E[g]-I[g] == (m-1)*(m-2 if g in S else m)
                regular = all(len({I[g] for g in V}) <= 1 for V in (S, U))
                assert regular == all(closed[j] for j in family)
                u = sum(not closed[j] for j in family)
                p = next(d for d in range(2, n+1) if n % d == 0)
                assert m*(n-1) + u*(n-n//p) <= size-1
                if binary and m == 2:
                    trial = sum((I[g]-(0 if g in S else 2))**2 for g in S | U)
                    assert trial == 4*(n-1)+24*sum(quadruples[j] for j in family)
                if U:
                    a = 2 + Fraction(sum(I[g] for g in S), len(S))
                    b = Fraction(sum(I[g] for g in U), len(U))
                    c = Fraction(n+1-m, m)
                    error = sum((I[g]-(a-2 if g in S else b))**2 for g in S | U)
                    if m % 2:
                        assert error >= max(0, len(U)-m*(n-1))*max(0, 1-abs(b-m))**2
                    gap2 = max(2*a-n-b, 0)**2
                    assert 3*error >= u*gap2
                    for j in family:
                        if not closed[j]:
                            local = sum((I[g]-(a-2 if g in S else b))**2 for g in full[j] if g)
                            assert 3*local >= gap2
                    assert 4*size*error >= b*b*len(U)*max(b-c, 0)**2
            visit(family, possible & partners[i])
    visit((), set(range(len(T))))
    print(" x ".join(map(str, moduli)), len(T), "candidates,", dict(sorted(counts.items())))
    return sum(counts.values())


def sharp(k, t):
    # Z/9 x V x V. The graph changes at t points in an affine hyperplane.
    q = 2**k
    n = 3*q
    assert 0 < t < q/6 and 9*3*t*(q-2*t) < 2*q*q
    T = {(a, x, int(q//2 <= x < q//2+t)) for a in (0, 3, 6) for x in range(q)}
    B = {(a, 0, y) for a in (0, 1, 8) for y in range(q)}
    H = {(a, x, 0) for a, x, _ in T}
    def diff(A, B):
        return Counter(((a-b) % 9, x ^ u, y ^ v) for (a,x,y) in A for (b,u,v) in B)
    assert len(diff(T, B)) == len(diff(H, B)) == n*n
    D = diff(T, T)
    assert (3, 0, 0) in D and not set(D) <= T and not set(diff(B, B)) <= B
    assert {g for g in D if 2*D[g] >= n} == H
    delta = Fraction(sum(v for g, v in D.items() if g not in T), n*n)
    eta = Fraction(t, q)
    assert delta == 3*eta*(1-2*eta) and Fraction(len(T ^ H), n) == 2*eta
    print(f"Equality at n={n}, t={t}, delta={delta}, d={2*eta}")


def planes(q):
    # For prime q a point and a plane normal have the same representatives.
    assert q in (2, 3)
    P = [x for x in product(range(q), repeat=4) if next((a for a in x if a), 0) == 1]
    assert len(P) == (q+1)*(q*q+1)
    masks = [sum(1 << j for j, y in enumerate(P) if sum(a*b for a,b in zip(x,y)) % q == 0)
             for x in P]
    assert all(M.bit_count() == q*q+q+1 for M in masks)
    triple = {t for t in combinations(range(len(P)), 3)
              if (masks[t[0]] & masks[t[1]] & masks[t[2]]).bit_count() == q+1}
    candidates, total = [], 0
    for K in combinations(range(len(P)), q+1):
        seen = multiple = 0
        for i in K:
            multiple |= seen & masks[i]
            seen |= masks[i]
        single = seen & ~multiple
        c = sum(t in triple for t in combinations(K, 3))
        assert 2*single.bit_count() <= (q+1)*(q*q-q+2) + 6*q*c
        total += 1
        if q == 2:
            T = [0] + [int("".join(map(str, P[i])), 2) for i in K]
            candidates.append((T, single, c))
    assert total == {2:455, 3:91390}[q]
    print(f"PG(3,{q}): {total} point sets")
    if q == 2:
        count = valid = 0
        for (A,M,c), (B,N,d) in combinations(candidates, 2):
            # Direct sum enumeration independent of the plane count.
            tiles = len({x ^ y for x in A for y in B}) == 16
            assert tiles == ((M | N).bit_count() == len(P))
            if tiles:
                assert 3*q*(c+d) >= q*q-1
                valid += 1
            count += 1
        assert count == 103285
        print(f"PG(3,2): {count} pairs, {valid} tilings")


def dimension_six():
    # In F_2^6 the coordinate 3-space tiles, with a vanishing sum at j=3.
    T, B = range(8), range(0,64,8)
    assert len({x ^ y for x in T for y in B}) == 64
    r = len(T)-1
    j = sum(x % 2 == 0 for x in T if x)
    assert (r,j) == (7,3)
    assert sum((-1)**(x % 2) for x in T) == 2*j-(r-1) == 0


def arbitrary_tiles():
    # In C_n × C_3, move one point of C_n × {0} to another row.
    # This includes tiles missing zero. The prime n differs from 3,
    # so the horizontal subgroup is the only subgroup of order n.
    for n in (13, 17, 19):
        G = set(product(range(n), range(3)))
        H = {(i, 0) for i in range(n)}
        for j in range(n):
            T = H - {(j, 0)} | {(j, 1)}
            assert ((0, 0) in T) == (j != 0)
            assert T != {(-x % n, -y % 3) for x, y in T}
            D = Counter(((x-u) % n, (y-v) % 3) for x, y in T for u, v in T)
            L = sum(D[g] for g in G - T)
            assert 9*L < 2*n*n
            assert all(d*(n-d) <= L for d in D.values())
            assert {g for g in G if 2*D[g] >= n} == H
            t = len(T - H)
            assert 6*t < n and 3*t*(n-2*t) <= L
            # Every complement has a translate containing zero.
            for a, b in combinations(G - {(0, 0)}, 2):
                B = {(0, 0), a, b}
                if D[a] or D[b] or D[((a[0]-b[0]) % n, (a[1]-b[1]) % 3)]:
                    continue
                assert {((x+u) % n, (y+v) % 3) for x, y in H for u, v in B} == G
            assert {((x+1) % n, (y+v) % 3) for x, y in T for v in range(3)} == G
    print("Arbitrary tiles: 49 nonsymmetric tiles with unequal complement sizes")


if __name__ == "__main__":
    arbitrary_tiles()
    dimension_six()
    for q in (2,3):
        planes(q)
    groups = [(4,), (2,2), (9,), (3,3), (16,), (8,2), (4,4), (4,2,2), (2,2,2,2),
              (25,), (5,5), (36,), (18,2), (12,3), (6,6)]
    assert {prod(g) for g in groups} == {4, 9, 16, 25, 36}
    print("Groups, candidates and counts of unordered tiling families by m")
    print("Total", sum(audit(g) for g in groups))
    for k, t in [(5,1), (6,1), (6,2), (7,3), (7,5)]:
        sharp(k, t)
    for t in range(2,11,2):
        sharp(7,t)
