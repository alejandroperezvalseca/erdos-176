"""Recount missing incidences from individual sites and check the comparisons."""

from fractions import Fraction as R
from itertools import product
from math import ceil

from edges import CASES, charges, gap
from large import require
from quarter_audit import rational
from reverse_audit import band, compare


def by_site(k, i, j):
    p, q, n = k+1, k-1, k*k
    b = i+j
    u = k-b
    def a(x):
        return max(0, x//k-(x-p*i)//u)+max(0, q-x//k-(p*(q-i)-1-x)//u)
    def f(y):
        # x = y - ud is in A_j and x + kd = y + bd is in the square.
        lo = max((y-p*(q-j))//u+1, -(y//b))
        hi = min((y-p*j)//u, (n-1-y)//b)
        return (0 if lo > hi else
                max(0, min(hi, -((n-1-y)//k)-1)-lo+1)
                + max(0, hi-max(lo, y//k+1)+1))
    def cost(slot, other, count):
        best = R(0)
        for residue in range(p):
            values = [count(p*r+residue) for r in range(slot, q-slot)]
            best = max(best, R(max(values))+R(sum(values), len(values)))
        return ceil((q-2*other)*best)
    return cost(j, i, a), cost(i, j, f)


def local():
    for s in range(2, 9):
        for f in product((-1, 1), repeat=s):
            w = s*s-sum(f)**2
            m = [s-x*sum(f) for x in f]
            # Extreme indicator weights suffice for a fixed maximum.
            for length in range(1, s+1):
                total = sum(sorted(m, reverse=True)[:length])
                require(2*s*total <= (s+length)*w)


if __name__ == "__main__":
    local()
    for k in CASES:
        values = {(i, j): by_site(k, i, j)
                  for i in range(1, 12) for j in range(i, 12)}
        require(values == charges(k, 11), k)
        bounds = [(rational if k % 4 == 3 else band)(k, j) for j in range(12)]
        g = compare(k, bounds, 36, 8192, values)
        require(g == gap(k) and g > 0, k, g)
        print(k, g)
