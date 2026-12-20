"""Paired projections for Goss's conjecture. See notes/reverse.md."""

from functools import lru_cache
from math import isqrt

from kernel import allowance, missing
from large import require
from twin import ceiling, lower, upper


def strip(k, j):
    p, q = k+1, k-1
    s = q-2*j
    require(4*(j+1) <= p and s >= 8)
    base = lower(k, j)
    pair = 2*s*s-(2+2*j)**2-(4+2*j)**2
    gamma = (4*s-p)*p-16*(j+1)**2  # denominator 2p
    require(gamma >= 0)
    if p % 4 == 0:
        u = ceiling(p*p-2-8*(2*j+4)*p, 12)
    elif p % 3:
        u = ceiling(2*p*p-18-18*(2*j+5)*p, 18)
    else:
        return base
    first = ceiling(gamma*u+max(0, 2*p*pair-gamma*p), 2*p)
    if p % 4 == 0:
        return max(base, first)
    d = ceiling(p*p-4-2*(6*j+19)*p, 16)
    second = ceiling((2*s*s-8*(j+1)**2)*d, s)
    return max(base, min(first, second))


def projection(k, length, a, charges=None):
    """Emit a linear lower bound on ||H||² times an integer denominator."""
    p, q = k+1, k-1
    scale = 10**6
    require(length >= 1 and a > 0 and 4*(length+1) <= p)
    Q = 100*length*q
    w = [a*(length+1-j) for j in range(length+1)]
    c = [0]*(length+1)
    fee = 0
    for j in range(1, length+1):
        sj = q-2*j
        score = 3*isqrt((2*p*q-4*j*(p+q))*scale**2)-(3*p+10)*scale
        c[j] += 4*Q*w[j]*score
        fee += 8*Q*w[j]*sj*missing(k, j)*scale
        for i in range(1, j+1):
            si = q-2*i
            mult = (6 if i == j else 12)*scale*w[i]*w[j]
            left, right = ((2*i*si, 2*sj*ceiling(i*k, k-i)) if charges is None
                           else charges[i, j])
            c[j] -= mult*(si*((q if i == j else 1)+1)+left)
            c[i] -= mult*right
    for j in range(length, 0, -1):
        if c[j] < 0:
            c[j-1] += c[j]
            c[j] = 0
    return c, fee, 3*scale*Q**2


def check(k, length, a, parts=1024):
    p, q = k+1, k-1
    bases = [strip(k, j) for j in range(length+1)]
    low = bases[0]
    high = min(p*q*q, 2*min(upper(k, length) for length in range(1, isqrt(k)+2)))
    if low > high:
        return low-high
    c, fee, modulus = projection(k, length, a)
    deductions = [8*p*j*(q-2*j) for j in range(length+1)]
    step = ceiling(high-low+1, parts)
    margin = None
    for lo in range(low, high+1, step):
        hi = min(high, lo+step-1)
        cost = allowance(k, lo, hi)
        profit = c[0]*hi-fee+sum(c[j]*max(bases[j], lo-deductions[j])
                                for j in range(1, length+1))
        value = profit-modulus*cost
        margin = value if margin is None else min(margin, value)
    return margin


def parameters(k):
    if k % 4 == 3:
        return 11, 32
    return 10, 34


@lru_cache(maxsize=None)
def gap(k):
    require(191 <= k < 386 and k % 2, k)
    return check(k, *parameters(k))


if __name__ == "__main__":
    survived = [k for k in range(191, 386, 2) if gap(k) <= 0]
    print(len(survived), "inconclusive lengths", *survived)
    for k in (223, 237, 247, 253, 255, 261, 267, 385):
        print(k, *parameters(k), gap(k))
