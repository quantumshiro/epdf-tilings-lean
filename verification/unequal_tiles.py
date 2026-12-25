"""Theorem 2 for factors of unequal size. Run with Python 3.10 or later."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def operation(moduli, sign):
    def op(x, y):
        return tuple((a + sign*b) % m for a, b, m in zip(x, y, moduli, strict=True))
    return op


def subgroups(group, add, zero, order):
    """Extend each subgroup by one generator. Keep only divisors of order."""
    seen = {frozenset([zero])}
    pending = list(seen)
    while pending:
        S = pending.pop()
        if len(S) == order:
            yield S
            continue
        for v in group - S:
            U = set(S)
            x = v
            while x not in U:
                U.update(add(t, x) for t in S)
                x = add(x, v)
            H = frozenset(U)
            if order % len(H) == 0 and H not in seen:
                seen.add(H)
                pending.append(H)


def repair(T, sub):
    D = Counter(sub(x, y) for x, y in product(T, repeat=2))
    n = len(T)
    L = sum(v for g, v in D.items() if g not in T)
    assert 9*L < 2*n*n
    assert all(v*(n-v) <= L for v in D.values())
    H = {g for g, v in D.items() if 2*v >= n}
    assert len(H) == n and all(sub(x, y) in H for x, y in product(H, repeat=2))
    d = Fraction(len(T ^ H), n)
    delta = Fraction(L, n*n)
    # Equivalent to the upper bound involving a square root.
    assert 2*d <= 1 and 3*d*(1-d) <= 2*delta
    return H, delta, d


def mixed_case():
    mod = (9, 13, 3)
    G = set(product(*(range(m) for m in mod)))
    zero = (0, 0, 0)
    add, sub = (operation(mod, sign) for sign in (1, -1))
    T = {(a, x, int(x == 0)) for a, x in product([0, 3, 6], range(13))}
    B = set(product([1, 2, 3], [0], range(3)))
    assert zero not in T | B and {sub(zero, x) for x in T} != T

    def tiles(X, Y):
        return Counter(add(x, y) for x, y in product(X, Y)) == Counter(G)

    assert tiles(T, B)
    H, delta, d = repair(T, sub)
    assert H == set(product([0, 3, 6], range(13), [0])) and tiles(H, B)
    assert (delta, d) == (Fraction(37, 169), Fraction(2, 13))
    assert sum(add(x, y) not in T for x, y in product(T, repeat=2)) == 333
    partners = list(subgroups(G, add, zero, 9))
    assert len(partners) == 4 and not any(tiles(T, K) for K in partners)
    candidates = list(subgroups(G, add, zero, 39))
    assert H in candidates and sorted(len(T ^ K) for K in candidates) == [6, 52, 52, 52]

    # Quotient out the first-coordinate period {0,3,6}. Each of three
    # first-coordinate residues needs a complementary triple in C13 x C3.
    plane = set(product(range(13), range(3)))
    graph = {t[1:] for t in T}
    plus = operation((13, 3), 1)
    triples = [C for C in combinations(plane, 3)
               if len({plus(x, y) for x in graph for y in C}) == len(plane)]
    assert len(triples) == 13
    assert {frozenset(c) for c in triples} == {
        frozenset((x, y) for y in range(3)) for x in range(13)}
    assert all({plus((x, 0), y) for x in range(13) for y in C} == plane for C in triples)
    # Each of nine points has three independent lifts in the first coordinate.
    assert len(triples)**3 * 3**9 == 43243551
    print("Order 351: defect", delta, "distance", d, "all 13 quotient triples preserved")


def simultaneous():
    mod = (13, 3, 17, 3)
    add, sub = (operation(mod, sign) for sign in (1, -1))
    A = {(x, int(x == 0), 0, j) for x, j in product(range(13), range(3))}
    B = {(0, j, x, int(x == 0)) for x, j in product(range(17), range(3))}
    H = repair(A, sub)[0]
    K = repair(B, sub)[0]
    assert H != A and K != B
    target = Counter(product(*(range(m) for m in mod)))
    for X, Y in product([A, H], [B, K]):
        assert Counter(add(x, y) for x, y in product(X, Y)) == target
    print("Orders 39 and 51: all four pairs tile, including simultaneous replacement")


if __name__ == "__main__":
    mixed_case()
    simultaneous()
