"""Independent finite checks for the examples in the manuscript. Python 3.10+."""
from collections import Counter
from fractions import Fraction
from itertools import product, combinations

if not __debug__:
    raise RuntimeError("Enable Python assertions")


def verify(G, zero, sub, factors):
    """Algorithms 1 and 2. A failed tiling returns its witness, a successful one the diagnostics."""
    m, n = len(factors), len(factors[0])
    assert m >= 2 and n >= 2 and len(G) == n*n
    assert all(len(T) == n and zero in T and {sub(zero, x) for x in T} == T for T in factors)
    S = set.union(*factors) - {zero}
    U = G - S - {zero}
    owner, D = {}, Counter()
    for i, T in enumerate(factors):
        for x, y in product(T, repeat=2):
            if x == y:
                continue
            g = sub(x, y)
            if owner.setdefault(g, i) != i:
                return ("failure", owner[g] + 1, i + 1, g)
            D[g] += 1
    I = {g: D[g] - 2*(g in S) for g in G - {zero}}
    delta = Fraction(sum(c*c for c in I.values()))
    for V in (S, U):
        if V:
            delta -= Fraction(sum(I[g] for g in V)**2, len(V))
    err = delta / (m*n*n)
    avg = Fraction(sum(I[g] for g in U), m*n*n)
    if n >= 8*m and 16*avg < 1 and 12*m*err < 1:
        return True, 0, [(0, T) for T in factors]
    loss, high = [0]*m, [{zero} for _ in factors]
    for g, i in owner.items():
        if g in U:
            loss[i] += D[g]
        if 2*D[g] >= n:
            high[i].add(g)
    return delta == 0, err, [(Fraction(L, n*n), H if 9*L < 2*n*n else None)
                             for L, H in zip(loss, high)]


def nine():
    blocks = [{0, a, 9 - a} for a in (1, 2, 4)]
    fail, i, j, g = verify(set(range(9)), 0, lambda x, y: (x-y) % 9, blocks)
    assert fail == "failure" and 1 <= i < j <= len(blocks) and g != 0
    for k in (i, j):
        assert g in {(x-y) % 9 for x, y in product(blocks[k-1], repeat=2)}
    S = set.union(*blocks) - {0}
    inner = Counter((x-y) % 9 for T in blocks for x,y in product(T-{0}, repeat=2) if x != y)
    assert inner == Counter(S) and all(any((x-y)%9 not in T for x,y in product(T,repeat=2))
                                       for T in blocks)
    # Algorithm 1 does not assume that the punctured blocks are disjoint.
    assert verify(set(range(9)), 0, lambda x, y: (x-y)%9, [blocks[0]]*2)[:3] == ("failure", 1, 2)
    table = []
    for i in range(3):
        freq = Counter((x - y) % 9 for x, y in product(blocks[i], blocks[(i + 1) % 3]))
        assert all(freq[g] == freq[-g % 9] for g in range(9))
        table.append([freq[g] for g in range(5)])
    assert table == [[1, 2, 1, 1, 0], [1, 0, 2, 1, 1], [1, 1, 0, 1, 2]]
    for q in (2, 3, 5):
        lines = [[(j, 0) for j in range(q)], [(0, j) for j in range(q)],
                 [(j, j) for j in range(q)]]
        zero = (0, 0, 0)
        sets = [{(x, u, v) for x in B for u, v in L} - {zero}
                for B, L in zip(blocks, lines)]
        S = set.union(*sets)
        inner, outer = Counter(), Counter()
        for i, j in product(range(3), repeat=2):
            for (a, b, c), (x, y, z) in product(sets[i], sets[j]):
                g = ((a - x) % 9, (b - y) % q, (c - z) % q)
                (inner if i == j else outer)[g] += 1
        for g in product(range(9), range(q), range(q)):
            if g != zero:
                assert outer[g] == (2 if g in S else 6)
        assert inner[1, 0, 0] == 3*q - 2 and inner[1, 1, 0] == 2*q - 2
    print("Three-block cancellation and products over fields of orders 2, 3, 5 checked.")


def sharpness():
    for n in range(55, 101):
        T = {(x, 1 if x == 1 else n-1 if x == n-1 else 0) for x in range(n)}
        D = Counter(((x-u) % n, (y-v) % n) for (x, y), (u, v) in product(T, repeat=2))
        L = sum(c for g, c in D.items() if g not in T)
        assert Counter(D[g] for g in set(D)-T) == {n-4: 2, 2: 2*(n-3), 1: 2}
        assert L == 6*n-18 and 9*L < n*n
        assert {g for g, c in D.items() if 2*c >= n} == {(x, 0) for x in range(n)}
        if n == 64:
            G = set(product(range(n), repeat=2))
            def sub(x, y):
                return ((x[0]-y[0]) % n, (x[1]-y[1]) % n)
            K = {(x, 0) for x in range(n)}
            B = {(0, y) for y in range(n)}
            assert verify(G, (0, 0), sub, [K, B]) == (True, 0, [(0, K), (0, B)])
            assert Counter(D[g] for g in set(D)-T-B) == {60: 2, 2: 122, 1: 2}
            regular, err, repairs = verify(G, (0, 0), sub, [T, B])
            assert not regular and err > 0 and repairs == [(Fraction(366, 4096), K), (0, B)]
    print("Two-point perturbations checked for 55 <= n <= 100.")


def gold():
    # GF(64) with modulus X^6 + X + 1. Check all elements via the orbit of X.
    n, q = 64, 4
    powers = [1]
    for _ in range(n-1):
        x = powers[-1] << 1
        powers.append(x ^ 0b1000011 if x & 64 else x)
    assert powers[-1] == 1 and set(powers) == set(range(1, n))
    log = {x: j for j, x in enumerate(powers[:-1])}
    factors = [{(x, powers[(5*log[x]+k) % 63]) for x in log} | {(0, 0)}
               for k in (0, 21, 42)]
    for A, B in combinations(factors, 2):
        assert len({(x ^ u, y ^ v) for (x, y), (u, v) in product(A, B)}) == n*n
    blocks = [T - {(0, 0)} for T in factors]
    S = set.union(*blocks)
    U = set(product(range(n), repeat=2)) - S - {(0, 0)}
    I = Counter((x ^ u, y ^ v) for A in blocks for (x, y), (u, v) in product(A, repeat=2))
    assert {I[g] for g in S} == {q-2}
    assert {I[g] for g in U} == {0, q}
    b = Fraction(sum(I[g] for g in U), len(U))
    assert b == Fraction((q-1)*(n-q), n-q+2)
    err = sum((I[g]-b)**2 for g in U) / ((q-1)*n*n)
    assert err == Fraction((n-1)*(n*n-q*q), n*n*(n-q+2))
    check = verify(S | U | {(0, 0)}, (0, 0), lambda x, y: (x[0]^y[0], x[1]^y[1]), factors)
    assert check[:2] == (False, err) and all(H is None for _, H in check[2])
    print(f"Gold graphs over GF(64) checked: b = {b}, normalized squared error = {err}.")


def gold_selections(q, modulus):
    """All choices of at least two slopes over the cubic extension."""
    n = q**3
    powers = [1]
    for _ in range(n-1):
        x = powers[-1] << 1
        powers.append(x ^ modulus if x & n else x)
    assert powers[-1] == 1 and set(powers[:-1]) == set(range(1,n))
    rows = []
    used = set()
    for a in range(q-1):
        shift = a*((n-1)//(q-1))
        B = {(powers[i], powers[((q+1)*i+shift) % (n-1)]) for i in range(n-1)}
        I = Counter((x ^ u, y ^ v) for x,y in B for u,v in B if x != u)
        assert {I[g] for g in B} == {q-2} and set(I.values()) == {q-2,q}
        # The support includes B, so this tests disjointness after restoring zero.
        assert not used.intersection(I)
        used.update(I)
        hist = Counter(I.values())
        assert hist[q-2] == n-1
        rows.append(hist[q])
    count = 0
    for m in range(2,q):
        for chosen in combinations(rows, m):
            X = sum(chosen)
            Y = n*n-1-m*(n-1)-X
            assert X == m*(n-1)*(n//q-1) and Y == (n-1)*(n+1-m*n//q)
            b = Fraction(q*X, X+Y)
            assert b == Fraction(m*(n-q), n+1-m)
            err = (X*(q-b)**2+Y*b*b)/(m*n*n)
            assert err == Fraction((n-1)*(n-q)*((q-m)*n+q),n*n*(n+1-m))
            if (q,m) == (4,3):
                assert (X,Y) == (2835,1071)
            count += 1
    assert count == 2**(q-1)-q
    print(f"GF({n}): verified all {count} selections of two or more Gold graphs.")


def clique_checks():
    """Check the closed-neighbourhood convention and the need for h >= 3."""
    # On the 32 by 32 rook graph, translation reduces every pair to (0,g).
    q = 32
    G = set(product(range(q), repeat=2))
    zero = (0, 0)
    T = {x for x in G if 0 in x}
    def sub(x, y):
        return ((x[0]-y[0]) % q, (x[1]-y[1]) % q)
    h, k, a, b, c = 24, 3, q, q, 2
    assert h + 1 + k*c <= a and len(T) < k*h
    assert 1 + k*(c+k*c) < a and b+c < 2*h
    cliques = set()
    for g in G - {zero}:
        common = frozenset(t for t in T if sub(g, t) in T)
        if g not in T:
            assert len(common) == c
            continue
        assert len(common) == a and len(common - {g, zero}) == a-2
        cliques.add(common)
    # The entire closed common neighbourhood is a clique, hence the unique
    # maximal clique on the edge. Through zero it must be a subgroup.
    assert len(cliques) == 2
    for H in cliques:
        assert zero in H and len(H) >= h
        assert {sub(x, y) for x, y in product(H, repeat=2)} == H
    H, K = cliques
    assert H & K == {zero}
    assert {sub(x, y) for x, y in product(H, K)} == G
    # Each edge of C5 lies in a unique maximal 2-clique, but {0,1}
    # is not a subgroup of Z/5Z.
    for x in range(5):
        y = (x+1) % 5
        assert {z for z in range(5) if (z-x) % 5 in (4, 0, 1)
                and (z-y) % 5 in (4, 0, 1)} == {x, y}
    assert (0-1) % 5 not in {0, 1}
    print("Clique tests passed on the 32 x 32 rook graph and the 5-cycle.")


if __name__ == "__main__":
    nine()
    for N, T, B in [(9, {0,1,8}, {0,3,6}),
                    (81, {(c+x)%81 for c in (0,27,54) for x in (-1,0,1)},
                     {3*j%81 for j in range(-4,5)})]:
        n = len(T)
        _, _, out = verify(set(range(N)), 0, lambda x,y: (x-y)%N, [T,B])
        assert out[0] == (Fraction(2,9), None)
        D = Counter((x-y)%N for x,y in product(T, repeat=2))
        assert {g for g in D if 2*D[g] >= n} == T and 2 not in T
        assert Fraction(len(T ^ set(range(0,N,n))), n) == Fraction(4,3)
    print("Sharp cutoff at 2/9 checked in the cyclic groups of orders 9 and 81.")
    sharpness()
    gold()
    gold_selections(4, 0b1000011)
    gold_selections(8, 0b1000010001)
    clique_checks()
