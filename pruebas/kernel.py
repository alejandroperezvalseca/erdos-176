"""Integer comparisons for the periodic projection in notes/kernel.md."""

from functools import lru_cache
from math import isqrt

from large import require
from twin import ceiling, lower, upper


def root_up(n):
    return isqrt(n-1)+1 if n else 0


def choose(k, v, c):
    """Minimize the two m-dependent terms using their first differences."""
    m, end = 2, (k+1)//16
    while m < end:
        mid = (m+end)//2
        if 16*mid**2*(mid+1)*c*c >= k*k*(k+1)*v:
            end = mid
        else:
            m = mid+1
    return m


def allowance(k, lo, hi):
    """Upper bound for ||H||² valid whenever lo <= W0 <= hi."""
    p, q, t = k+1, k-1, k*(k-1)
    require(0 <= lo <= hi <= p*q*q, k, lo, hi)
    v = ceiling(p*q*q-lo, q*q)
    V, L = ceiling(hi, q)+4, ceiling(hi, q)+2
    # Squared norms and cross terms at the four slots.
    u = -12*lo + 8*(2*(q-1)*V+2*10*k) + 2*q*V
    u += 8*(6*L+2*V) + 48*(2*k+L) + 12*(2*k+2*L)
    # Norms of the smoothed part and its discrete primitive.
    c = root_up(t)+root_up(V)+root_up(v)
    m = choose(k, v, c)
    require(2 <= m <= p//16, m)
    smooth = ceiling(k*(4*p-7*m)*v, 8*m)+ceiling(4*k*p*p, q*q)
    smooth += ceiling(4*m*(m-1)*c*c, k) + 8*root_up(t*p)
    return ceiling(u, 18)+smooth


def missing(k, j):
    """Count omitted terms at the exterior slot -1 on the two outer rows."""
    a = max(0, k-1-j*j-3*j)
    r, z = divmod(a, j+1)
    return (j+1)*r*(r+1)+2*z*(r+1)-ceiling(a, j+1)


def slots(k, scale):
    p, q = k+1, k-1
    previous = 0
    for j in range(1, p//4):
        s = q-2*j
        score = isqrt(2*p*s*scale**2)-(p+2*j)*scale-ceiling(10*scale, 3)
        score -= previous
        weight = score//s
        if weight <= 0:
            break
        fee = ceiling(2*s*missing(k, j)*scale, 3)
        value = weight*(2*score-s*weight)
        yield value, lower(k, j), 8*p*j*s, 2*weight*fee
        previous += ceiling(s*weight, q)


@lru_cache(maxsize=None)
def gap(k, scale=10**5, parts=128):
    """A positive gap rules out every possible strip variance W0."""
    require(191 <= k < 818 and k % 2, k)
    p, q = k+1, k-1
    low = lower(k, 0)
    high = min(p*q*q, 2*min(upper(k, length) for length in range(1, isqrt(k)+2)))
    if low > high:
        return low-high
    terms = list(slots(k, scale))
    step = ceiling(high-low+1, parts)
    margin = None
    for lo in range(low, high+1, step):
        hi = min(high, lo+step-1)
        cost = allowance(k, lo, hi)
        profit = sum(v*max(base, lo-loss)-fee for v, base, loss, fee in terms)
        g = profit-cost*q*scale**2
        margin = g if margin is None else min(g, margin)
    return margin


if __name__ == "__main__":
    for even in (True, False):
        group = [k for k in range(191, 818, 2) if ((k+1) % 4 == 0) == even]
        survived = [k for k in group if gap(k) <= 0]
        print("even h" if even else "odd h", "last inconclusive", max(survived))
        print(len(survived), *survived)
