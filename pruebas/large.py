"""Independent finite tests for the counts in notes/large.md and notes/mixed.md."""

from collections import Counter
from itertools import combinations, product
from math import isqrt


def require(condition, *message):
    if not condition:
        raise ArithmeticError(message)


def cyclic(p):
    """Check all paired reference words and all balanced cyclic columns."""
    h = p//2
    cases = 0
    references = []
    for half in product((-1, 1), repeat=h):
        w = half + tuple(-x for x in half)
        a = {d for d in range(p) if w[d] == w[2*d % p]}
        b = {d for d in range(p) if w[d] == w[2*d % p] == w[4*d % p]}
        require(len(a) == h and b <= a, p, w)
        twice = {2*d % p for d in b}
        require(twice <= a and len(twice) == len(b), p, w)
        references.append((w, a, b))
    for positive in combinations(range(p), h):
        g = tuple(1 if i in positive else -1 for i in range(p))
        delta = [sum(g[i] != g[(i-d) % p] for i in range(p)) for d in range(p)]
        for d in range(p):
            require(2*delta[d] + delta[2*d % p] <= 2*p, p, g, d)
        for w, short, allowed in references:
            count = sum(g[i] == w[d] and g[(i-d) % p] != g[i]
                        for d in allowed for i in range(p))
            require(2*count == sum(delta[d] for d in allowed), p, g, w)
            require(6*count <= p*p, p, g, w)
            first = sum(g[i] == w[d] and g[(i-d) % p] != g[i]
                        for d in short for i in range(p))
            require(2*first == sum(delta[d] for d in short), p, g, w)
            require(4*first + 2*count <= p*p, p, g, w)
            cases += 1
    return cases


def incidence(p):
    """Verify both orientations, all indices and each of the seven multiplicities."""
    k = p-1
    q = p-2
    hits = {(s, t): Counter() for s in (0, 1) for t in range(1, 5-s)}
    for i in range(3, q-2):
        for j in range(q+1):
            if i == j:
                continue
            d = i-j
            for (s, t), counter in hits.items():
                x = (i if s else j)*p+t*d
                require(0 <= x < p*q and x % p == (t*d) % p, p, i, j, s, t)
                counter[x] += 1
            require(0 <= p*j and p*i <= p*q and p*j+p*d == p*i, p, i, j)
    for (s, t), counter in hits.items():
        require(max(counter.values(), default=0) <= t, p, s, t)


def selected(w):
    """Test all seven injections using the unique wrong sign at each site."""
    p = len(w)
    require(p % 3 != 0, p)
    for late, t in [(False, 1), (True, 1), (False, 2), (True, 2),
                    (False, 3), (True, 3), (False, 4)]:
        seen = set()
        for i in range(3, p-4):
            for j in range(p-1):
                if i == j:
                    continue
                d = i-j
                x = (i if late else j)*p+t*d
                actual = -w[x % p]
                if t == 2 and w[d] != (w[2*d % p] if late else actual):
                    continue
                if t == 4 and not w[d] == w[2*d % p] == actual:
                    continue
                require(x not in seen, p, w, late, t, i, j, x)
                seen.add(x)


def shifts(k):
    """Exhaust the one-dimensional local words up to global reversal of all signs."""
    p = k+1
    count = 0
    for inner in product((-1, 1), repeat=p+3):
        x = (-1,) + inner
        if x[p] != 1 or sum(x[1:p]) != 1:
            continue
        if any(abs(sum(x[u:u+k])) != 1 for u in range(6)):
            continue
        for length in range(1, 5):
            if all(x[t] == x[p+t] for t in range(1, length)):
                require(x[length] == 1, k, x, length)
        count += 1
    return count


def majority(q):
    for x in range(-q, q+1, 2):
        for y in range(-q, q+1, 2):
            if abs(x+y) > 4:
                continue
            cost = q-abs(x-y)//2
            require(2*q*cost <= 2*q*q-x*x-y*y+8, q, x, y)


def constants():
    # For p >= 10^6, p²/12 > 80 p√p + 7p/2.
    require(1000**2-960*1000-42 > 0)
    require(2*1000 > 960)
    # For k >= 100, (14/3) k² √k / (k-1) + 2(k+1)/(k-1) <= 5 k √k.
    require((100-15)*100*isqrt(100) > 6*(100+1))
    for k in (3, 104, 1000, 57283, 57284, 1000000):
        diff = 6*(k-1)*(k*k-76*k-5)-(16*104*103+3*(k-1))*k*k-624*(k+1)
        require(diff == (3*k-171851)*k*k-198*k-594)
        require((diff > 0) == (k >= 57284))


if __name__ == "__main__":
    constants()
    for q in range(2, 102, 2):
        majority(q)
    print("Cyclic pairs checked", sum(cyclic(p) for p in range(2, 14, 2)))
    print("Local words checked", sum(shifts(k) for k in range(5, 16, 2)))
    for p in list(range(10, 64, 2)) + [64, 100, 128, 180, 256]:
        incidence(p)
        if p % 3:
            for half in product((-1, 1), repeat=min(3 if p > 16 else 8, p//2)):
                left = (half*(p//2))[:p//2]
                selected(left + tuple(-x for x in left))
    print("All seven multiplicity checks passed through p = 256 on the stated sample.")
