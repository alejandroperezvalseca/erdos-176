"""Second calculation for the shorter part of the proof in notes/square.md."""

from fractions import Fraction as R
from math import ceil, isqrt

from large import require
from profile_audit import upper
from reverse_audit import polynomial
from square import short_check, strip


def lower(k, j):
    h = (k+1)//2
    s = 2*(h-1-j)
    a = 2*(j+1)
    bounds = [2*s*s-a*a-(a+2)**2]
    for r in (3, 5, 7):
        if h % r == 0:
            bounds.append(2*(h//r)*(s*s-(r*a)**2))
    if h % 2 and h % 3 == 0:
        return max(bounds)
    # Check every integer m, independently of the endpoint argument.
    best = [None, None]
    for m in range(1, s+1):
        value = 2*s*s-2*(s-m)**2-2*min(m, a)**2
        if h % 2 == 0:
            prices = (3*m+2*min(m, h)+2*min(2*m, h),)
        else:
            prices = (2*min(m, h), m)
        for t, price in enumerate(prices):
            if best[t] is None or value*best[t][1] < best[t][0]*price:
                best[t] = value, price
    if h % 2:
        goals = [ceil(R(4*h*h, 9))-1-2*h*(2*j+5),
                 ceil(R(2*h*h-2-2*h*(6*j+19), 8))]
    else:
        goals = [R(3, 4)*(2*h*h-1)-12*h*(j+2)]
    bounds.append(min(ceil(max(0, goal)*R(*best[i])) for i, goal in enumerate(goals)))
    return max(bounds)


def rational(k):
    bounds = [lower(k, j) for j in range(12)]
    require(bounds == [strip(k, j) for j in range(12)], k)
    c, fee = polynomial(k, 11, 36)
    require(min(c) >= 0)
    den = 3*10**6*(1100*(k-1))**2

    def prove(start, stop):
        # Half-open intervals.
        target = upper(k, start, stop-1)
        value = sum(c[j]*max(bounds[j], start-8*j*(k+1)*(k-1-2*j))
                    for j in range(12))-fee
        if value > target:
            return 1, (value-target)*den
        require(stop-start > 1, k, start, stop)
        mid = (start+stop+1)//2
        a, b = prove(start, mid)
        x, y = prove(mid, stop)
        return a+x, min(b, y)

    return prove(bounds[0], (k+1)*(k-1)**2+1)


def original():
    """Pending list at e764b83, after the earlier divisor and cyclic bounds."""
    for k in range(159, 5769, 2):
        if k % 4 == 3 and k >= 5597:
            continue
        if any((k+1) % r == 0 for r in range(3, isqrt(k//100)+1, 2)):
            continue
        yield k


if __name__ == "__main__":
    matrix = set(range(3, 202, 2)) | {205}
    exact = {207, 211, 213, 217, 225, 231, 235, 241}
    simple = set(range(3, 1940, 2))-matrix-exact
    n = 0
    for k in sorted(simple):
        count, result = rational(k)
        require((count, result) == short_check(k) and result > 0, k)
        n += count
    print(len(simple), "lengths and", n, "intervals reproduced")
    old = set(original())
    require(len(old) == 1724 and len(matrix | simple | exact) == 969)
    counts = [len(zone & old) for zone in (matrix, simple, exact)]
    counts.append(sum(k >= 1940 for k in old))
    require(sum(counts) == len(old))
    print("Original 1724 by matrix, short comparison, column scores and tail", *counts)
