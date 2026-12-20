"""Cross-check the proof in notes/linear.md, using only the standard library.

The small strings and index sets are regression tests. The polynomial checks
are exhaustive by degree. None of these tests searches for avoiding signings.
"""

from collections import Counter
from itertools import product
from random import Random


def require(test, *info):
    if not test:
        raise ArithmeticError(info)


def words():
    count = 0
    for s in range(1, 15):
        for z in product((-1, 1), repeat=s):
            ends = 0 if s == 1 else (z[0] != z[1]) + (z[-1] != z[-2])
            corr = sum((5 - g) * sum(a * b for a, b in zip(z, z[g:])) for g in range(1, 5))
            rhs = 4 * s + 8 + corr - 2 * ends
            require(10 * abs(sum(z)) <= rhs, z)
            count += 1
    print(count, "sign strings checked")


def indexing(k):
    n = k * k + 3 * k
    m = (k - 1) // 2
    p = k + 1
    rng = Random(k)
    x = [rng.choice((-1, 1)) for _ in range(n)]

    def ap(a, d, length):
        require(d > 0 and 0 <= a and a + (length - 1) * d < n, a, d, length)
        return sum(x[a : a + d * length : d])

    slots = {}
    total = 0
    for A in range(0, 4 * k, k):
        E = 0
        for b in range(A, A + k):
            for i in range(k):
                for d in range(1, k + 1):
                    a = (k - d) * i + b
                    slots.setdefault((a, d), []).append(i)
                    E += x[k * i + b] * ap(a, d, k)
        total += E
        # The exact identity before imposing S^2 = 1 on the two deletions.
        rhs = k**3
        starts = set()
        for r in range(1, k):
            for a in range(A, A + k * (k - r)):
                starts.add((a, r))
                Z = ap(a, r, k + 1)
                rhs += Z * Z - 1 - (ap(a, r, k)**2 + ap(a + r, r, k)**2) // 2
        require(E == rhs, "block", k, A)
        charged = Counter()
        for c in range(p):
            col = range(A + c, A + k*k, p)
            require(len(col) == k - (c != 0))
            require(col[0] >= p or col[0] + (k - 1) * p < n)
            for i, a in enumerate(col):
                for r in range(1, len(col) - i):
                    require((a, r) in starts and (a + r, r) in starts)
                    charged[a, r] += 1
                    charged[a + r, r] += 1
                    if x[a] != x[a + p*r]:
                        require(ap(a, r, p)**2 + ap(a + r, r, p)**2 >= 4)
        require(max(charged.values()) <= 2)

    require(len(slots) == 4*k*k + k*(k-1)**2 // 2)
    require(sum(map(len, slots.values())) == 4*k**3)
    second = 0
    correlations = [Counter() for _ in range(5)]
    for (a, d), indices in slots.items():
        w = sorted(indices)
        require(w == list(range(w[0], w[-1]+1)))
        second += ap(a, d, k) * sum(x[a+i*d] for i in w)
        mirror = slots[n-1-a-(k-1)*d, d]
        require(w == sorted(k-1-i for i in mirror))
        for g in range(1, 5):
            for i in w[:-g]:
                correlations[g][a+i*d, a+(i+g)*d] += 1
    require(total == second)

    for g in range(1, 5):
        pairs = Counter()
        for i in range(k - g):
            for b in range(g*k, 4*k):
                a = k*i + b
                for d in range(1, k+1):
                    pairs[a, a+g*d] += 1
            B = k*(i+g)
            for c in range(g):
                for j in range(1, k+1):
                    for t in range(1, k+2-j):
                        pairs[B+c-j*g, B+c+(t-1)*g] += 1
        require(correlations[g] == pairs, "correlation", k, g)

    seen = set()
    for i in range(k-1):
        for b in (range(k-1, 4*k) if i == 0 else range(4*k-m, 4*k)):
            require(k*i+b+k < n)
            for d in range(1, (k if i == 0 else k-(4*k-b)) + 1):
                key = ((k-d)*i+b, d)
                require(key not in seen and sorted(slots[key])[:2] == [i, i+1])
                seen.add(key)


def polynomial():
    # With k = 101 + 2t, both sides below have degree at most three in t.
    for t in range(4):
        k = 101 + 2*t
        m = (k-1)//2
        P = 4*k*k + k*(k-1)**2//2
        changes = (k-2)*m*(m-1)+2*(3*k+1)*m
        lower = 4*k*k + 2*(k*k-1 + k*((k-1)**2-4))
        corr = sum((5-g)*(k-g)*((4-g)*k+g*(3*k-1)//2) for g in range(1, 5))
        upper = 16*k**3 + 8*P + corr - 2*changes
        y = 2*t
        require(2*(10*lower-upper) == y**3 + 201*y**2 + 10104*y + 304)
    print("Cubic identity checked at four distinct points")


if __name__ == "__main__":
    words()
    for length in range(5, 24, 2):
        indexing(length)
    print("All indices and pair multiplicities checked for odd k from 5 to 23")
    polynomial()
