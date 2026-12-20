"""Finite integer certificates for the two-column argument in notes/twin.md."""

from math import isqrt

from large import require


def ceiling(x, y):
    require(y > 0, y)
    return -((-x)//y)


def upper(k, length):
    """Integer upper bound for the energy B with triangular weights."""
    require(1 <= 2*length <= k+1, k, length)
    n, q, t = k*k, k-1, k*(k-1)
    a = length*(length+1)//2
    b = a*(2*length+1)//3
    c = a*(length-1)//3
    m = sum((i*(i+1)//2)**2 for i in range(1, length))
    return (n*q*b + 4*(n+t)*a*c + 2*t*m - 2*n*(a*a-b)
            - t*(length**2+2*a*(a-length)))//(a*a)


def lower(k, j):
    """Lower bound for the variance W_j, using all applicable tests."""
    p, q = k+1, k-1
    s, h = q-2*j, p//2
    require(4*(j+1) <= p and s >= 8, k, j)
    # A balanced column on the main diagonal and its interlaced partner.
    base = 2*s*s-(2+2*j)**2-(4+2*j)**2
    best = base
    r = next((r for r in range(3, h+1, 2) if p % r == 0), None)
    if r is not None:
        best = max(best, (p//r)*(s*s-4*r*r*(j+1)**2))

    # Apply the two cyclic counts to the same strip.
    fee = (2*j+5)*p
    gamma = (4*s-p)*p-16*(j+1)**2  # denominator 2p
    require(gamma >= 0, k, j)
    if h % 2 == 0:
        u = ceiling(p*p-2-8*fee, 12)
        best = max(best, ceiling(gamma*u, 2*p))
    elif p % 3:
        u = ceiling(p*p-2-12*fee, 12)
        first = ceiling(gamma*u, 2*p)
        d = ceiling(3*p*p-8-6*(6*j+19)*p, 48)
        second = ceiling((2*s*s-8*(j+1)**2)*d, s)
        best = max(best, min(first, second))
    return best


def gap(k, scale=10**6):
    """A positive value rules out an avoiding word of length k²."""
    require(k >= 31 and k % 2 and scale > 0, k, scale)
    p, q = k+1, k-1
    limit = min(upper(k, length) for length in range(1, isqrt(k)+2))
    total, previous = 0, 0
    for j in range(p//4):
        s = q-2*j
        score = isqrt(2*p*s*scale**2)-(p+2*j)*scale
        weight = (score-previous)//s
        if weight <= 0:
            break
        value = weight*(2*(score-previous)-s*weight)
        total += value*lower(k, j)
        previous += (s*weight+q-1)//q
    return total-2*q*scale**2*limit


if __name__ == "__main__":
    for even in (True, False):
        group = [k for k in range(31, 1940, 2) if ((k+1) % 4 == 0) == even]
        results = [(k, gap(k)) for k in group]
        print("even h" if even else "odd h", "last inconclusive",
              max(k for k, g in results if g <= 0))
        print("certified", sum(g > 0 for k, g in results))
