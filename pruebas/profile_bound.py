"""Exact comparisons for the column calculation in notes/profile.md.

All values use Python integers. The lower side has common denominator 3 Q^2.
"""

from functools import lru_cache
from itertools import accumulate
from math import isqrt

from kernel import missing
from large import require
from twin import ceiling

CASES = (207, 211, 213, 217, 225, 231, 235, 241)
LENGTH = 11
HEIGHT = 36
PARTS = 8192


def upper(k, lo, hi):
    """Upper bound for ||H||² on the entire indicated interval."""
    p, q, t = k+1, k-1, k*(k-1)
    require(0 <= lo <= hi <= p*q*q)
    v = p-lo//(q*q)
    V, L = ceiling(hi, q)+4, ceiling(hi, q)+2
    a, b = max(0, (lo//(q*q)-3)//2), q+5
    exterior = (q-1)*V+(a+b)*L-a*b*(k+2)
    require(0 <= a <= b and exterior >= 0)
    # The first block is scaled by 18.
    base = -12*lo+8*(2*(q-1)*V+20*k)+exterior
    base += 8*(6*L+2*V)+48*(2*k+L)+12*(2*k+2*L)
    c = isqrt(t-1)+1+isqrt(V+v-1)+1
    smooth = min(ceiling(k*(4*p-7*m)*v, 8*m)+ceiling(4*m*(m-1)*c*c, k)
                 for m in range(2, p//16+1))
    return ceiling(base, 18)+smooth+ceiling(4*k*p*p, q*q)+8*q


def losses(k, w):
    """Accumulate penalties at sites by adding constant intervals for each step."""
    p, q, n = k+1, k-1, k*k
    s = [q-2*j for j in range(len(w))]
    cost = [0]*len(w)
    data = [[0]*(n+1) for _ in w]

    def add(j, lo, hi, value):
        if lo < hi:
            require(j*p <= lo and hi <= (q-j)*p)
            data[j][lo] += value
            data[j][hi] -= value

    for j in range(1, len(w)):
        for i in range(1, j+1):
            factor = (6 if i == j else 12)*w[i]*w[j]
            cost[j] += factor*s[i]*((q if i == j else 1)+1)
            for d in range(-q, q+1):
                if not d:
                    continue
                start = max(p*j, -k*d)
                end = min(p*(q-j), n-k*d)
                if start >= end:
                    continue
                offset = (k-i-j)*d
                add(j, start, min(end, p*i-offset), 2*factor*s[i])
                add(j, max(start, p*(q-i)-offset), end, 2*factor*s[i])
                low = max(start+offset, p*i)
                high = min(end+offset, p*(q-i))
                add(i, low, min(high, k*d), 2*factor*s[j])
                add(i, max(low, n+k*d), high, 2*factor*s[j])
    return cost, data


def column(k, j, Q, weight, cost, data):
    """Scores indexed by |F_j|, before any use of the diagonal cycles."""
    p, s = k+1, k-1-2*j
    values = list(accumulate(data))
    penalty = [0]*(s+1)
    for b in range(p):
        col = sorted(values[j*p+b:(k-1-j)*p:p], reverse=True)
        require(len(col) == s and col[-1] >= 0)
        total = sum(col)
        prefix = 0
        for m in range(1, s//2+1):
            prefix += col[m-1]
            t = s-2*m
            penalty[t] = max(penalty[t], 2*m*total+2*t*prefix)

    score = [0]*(s+1)
    for t in range(0, s+1, 2):
        var = s*s-t*t
        twice = (s-t)*((s+t)**2-2*(p-2*j)*t-8*j*j)
        score[t] = (2*Q*weight*(3*twice-(12*j+20)*var)
                    -cost*var-penalty[t])
        require(score[t] >= 0, k, j, t)
    return score


def prices(k, j):
    p = k+1
    if p % 4 == 0:
        yield (3*(p*p//2-1-4*(2*j+4)*p),
               lambda m: 12*m+4*min(2*m, p)+4*min(4*m, p))
    else:
        require(p % 3 != 0)
        yield ceiling(2*p*p-18-18*(2*j+5)*p, 18), lambda m: min(2*m, p)
        yield ceiling(p*p-4-2*(6*j+19)*p, 16), lambda m: m


def pair(k, j, score, rate):
    """Subtract rate times the variance. Estimate the rest by the cycle counts."""
    s, a = k-1-2*j, 2*j+2
    residual = [score[t]-rate*(s*s-t*t) for t in range(0, s+1, 2)]
    require(min(residual) >= 0 and residual[-1] == 0)
    best = [None]*(s+1)
    axis = None
    for m in range(1, s+1):
        for d in range(m % 2, min(m, a)+1, 2):
            u, v = abs(s-m-d), s-m+d
            value = residual[u//2]+residual[v//2]
            if best[m] is None or value < best[m]:
                best[m] = value
            if u <= a and v <= a+2 and (axis is None or value < axis):
                axis = value
    require(axis is not None and all(x is not None for x in best[1:]))
    bounds = []
    for target, price in prices(k, j):
        def minimum(count):
            return min(ceiling(max(0, count)*best[m], price(m))
                       for m in range(1, s+1))
        bounds.append(max(minimum(target), axis+minimum(target-price(s))))
    return min(bounds)


def terms(k, length=LENGTH, height=HEIGHT):
    p, q = k+1, k-1
    require(k >= 191 and k % 2 and length > 0 and 4*(length+1) <= p)
    Q = 100*length*q
    w = [height*(length+1-j) for j in range(length+1)]
    cost, data = losses(k, w)
    lines = []
    fee = 0
    for j in range(1, length+1):
        s = q-2*j
        score = column(k, j, Q, w[j], cost[j], data[j])
        rate = min(score[t]//(s*s-t*t) for t in range(0, s, 2))
        constant = pair(k, j, score, 0)
        affine = pair(k, j, score, rate)-rate*8*p*j*s
        lines.append((constant, affine, rate))
        fee += 8*Q*w[j]*s*missing(k, j)
    return lines, fee, 3*Q*Q


@lru_cache(maxsize=None)
def gap(k):
    require(k in CASES)
    lines, fee, den = terms(k)
    high = (k+1)*(k-1)**2
    step = ceiling(high+1, PARTS)
    answer = None
    for lo in range(0, high+1, step):
        hi = min(high, lo+step-1)
        low = sum(max(c, a+b*lo) for c, a, b in lines)-fee
        value = low-den*upper(k, lo, hi)
        answer = value if answer is None else min(answer, value)
    return answer


if __name__ == "__main__":
    for k in CASES:
        g = gap(k)
        print(k, g)
        require(g > 0, k, g)
