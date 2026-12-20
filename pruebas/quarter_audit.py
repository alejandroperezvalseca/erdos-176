"""Separate checks of the quarter-turn argument with rational arithmetic."""

from fractions import Fraction as R
from itertools import product
from math import ceil
from random import Random

from cap import tests
from large import require
from quarter import gap, strip_bound
from reverse_audit import changes, compare


def verify_cycle(deltas, selected):
    p = len(deltas)
    u = p//4
    estimate = 0
    for i in range(u):
        a, b = [deltas[t] for t in range(i, p, u) if t in selected]
        estimate += 4*(a+b)+4*min(2*(a+b), p)
    require(estimate >= 3*sum(deltas), deltas, selected, estimate)


def exercises():
    count = 0
    for p in (4, 8, 12):
        vectors = {changes((1,)+w) for w in product((-1, 1), repeat=p-1)}
        for selected, _ in tests(p):
            for d in vectors:
                verify_cycle(d, selected)
                count += 1
        for x, y, z in product(range(p+1), repeat=3):
            cost = 4*(x+y+2*z)+4*min(2*x, p)+4*min(2*y, p)+4*min(4*z, p)
            require(cost >= 4*(x+y+2*z)+4*min(2*(x+y+2*z), p))
    rng = Random(176)
    for p in range(16, 252, 4):
        for _ in range(12):
            x, y = [changes([rng.randrange(2) for _ in range(p)]) for _ in range(2)]
            selected = {i+rng.randrange(2)*(p//2) for i in range(p//2)}
            verify_cycle([(a+b)//2 for a, b in zip(x, y)], selected)
            count += 1
    return count


def rational(k, j):
    h = (k+1)//2
    r = h-1-j  # half the number of signs per column
    limit = h
    def ratio(m):
        a = min(m, 2*j+2)
        variance = 2*(2*r)**2-2*(2*r-m)**2-2*a*a
        return variance/(3*m+2*min(m, limit)+2*min(2*m, limit))
    return ceil(R(3, 4)*(2*h*h-1-16*h*(j+2))*min(ratio(m) for m in range(1, 2*r+1)))


if __name__ == "__main__":
    print("Cyclic checks", exercises())
    for k in range(243, 248, 4):
        bounds = [rational(k, j) for j in range(11)]
        require(bounds == [strip_bound(k, j) for j in range(11)])
        g = compare(k, bounds, 32, 8192)
        require(g == gap(k) and g > 0, k, g)
        print(k, g)
