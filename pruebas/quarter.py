"""A quarter-turn estimate for the Goss bound. See notes/quarter.md."""

from functools import lru_cache

from kernel import allowance
from large import require
from reverse import projection
from twin import ceiling


def strip_bound(k, j):
    p, s = k+1, k-1-2*j
    require(p % 4 == 0 and s >= 2*j+2)
    target = 3*(p*p//2-1-4*(2*j+4)*p)
    require(target > 0)
    # Compare one pair of columns at a time, before rounding up.
    def lower(m):
        variance = 2*m*(2*s-m)-2*min(m, 2*j+2)**2
        price = 12*m+4*min(2*m, p)+4*min(4*m, p)
        return ceiling(variance*target, price)
    return min(lower(m) for m in range(1, s+1))


def compare(k, bounds, height, parts=8192, charges=None):
    """Cover the whole range of W without an upper bound on B."""
    p, q = k+1, k-1
    length = len(bounds)-1
    c, fee, den = projection(k, length, height, charges)
    low, high = bounds[0], p*q*q
    require(low <= high and c[0] <= 0 and min(c[1:]) >= 0)
    step = ceiling(high-low+1, parts)
    deductions = [8*p*j*(q-2*j) for j in range(length+1)]
    margin = None
    for lo in range(low, high+1, step):
        hi = min(high, lo+step-1)
        cost = allowance(k, lo, hi)
        value = c[0]*hi-fee-cost*den
        for j in range(1, length+1):
            value += c[j]*max(bounds[j], lo-deductions[j])
        margin = value if margin is None else min(margin, value)
    return margin


@lru_cache(maxsize=None)
def gap(k):
    require(k % 4 == 3 and 243 <= k <= 247, k)
    return compare(k, [strip_bound(k, j) for j in range(11)], 32)


if __name__ == "__main__":
    for k in range(243, 248, 4):
        result = gap(k)
        require(result > 0, k, result)
        print(k, result)
