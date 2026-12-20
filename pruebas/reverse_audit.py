"""Independent checks for notes/reverse.md."""

from fractions import Fraction as R
from itertools import product
from math import ceil, isqrt
from random import Random

from cap import tests
from kernel_audit import root, slow_missing
from large import require
from reverse import gap, parameters, projection, strip
from twin_audit import rational_strip, triangular


def changes(signs):
    p = len(signs)
    return tuple(sum(signs[i] != signs[i-d] for i in range(p)) for d in range(p))


def parity(p, x, y, selected, later):
    z = [(a+b)//2 for a, b in zip(x, y)]
    volume = sum(min(2*z[d], p) for d in selected)
    tally = 2*sum(z[d] for d in selected)+sum(z[d] for d in later)
    require(9*volume >= 2*p*p-18 or 2*tally >= p*p-4, p, x, y)


def cycles():
    count = 0
    for p in (6, 10, 14):
        words = [a+(1,) for a in product((-1, 1), repeat=p-1) if abs(sum(a)+1) <= 2]
        full = {changes(a) for a in words if sum(a) == 0}
        other = {changes(a) for a in words}
        for first, later in tests(p):
            for x in full:
                for y in other:
                    parity(p, x, y, first, later)
                    count += 1
    rng = Random(176)
    for p in (22, 38, 46, 74, 106, 202, 254, 314, 386):
        for _ in range(25):
            h = p//2
            x, y = [1, -1]*h, [1, -1]*(h-1)+[1, 1]
            rng.shuffle(x)
            rng.shuffle(y)
            first = {d+h*rng.randrange(2) for d in range(h)}
            later = [d for d in range(p) if d not in first and 2*d % p in first]
            parity(p, changes(x), changes(y), first, later)
            count += 1
    return count


def edges(k, m):
    """Count both types of missing reverse incidence by their actual endpoints."""
    n, p, q = k*k, k+1, k-1
    for j in range(1, m+1):
        for i in range(1, j+1):
            t = k-i-j
            for x in range(j*p, (q-j)*p):
                left = x-(x//k)*t
                right = x+(q-x//k)*t
                lost = max(0, ceil(R(i*p-left, t)))+max(0, 1+(right-p*(q-i))//t)
                require(lost <= i, k, i, j, x)
        # For a fixed exterior slot, each step determines the interior site.
        for y in range(j*p, (q-j)*p):
            count = y//(k-j)+(n-1-y)//(k-j)-q
            require(count <= ceil(R(k*j, k-j)), k, j, y)


def band(k, j):
    p, s = k+1, k-1-2*j
    base = rational_strip(k, j)
    if p % 4 and p % 3 == 0:
        return base
    first = (2*j+5)*p
    if p % 4 == 0:
        u = ceil((R(p*p-2, 4)-2*(first-p))/3)
    else:
        u = ceil((R(2*p*p, 9)-2-2*first)/2)
    price = 2*s-p//2-R(8*(j+1)**2, p)
    pair = 2*s*s-4*((j+1)**2+(j+2)**2)
    value = ceil(max(u*price, (u-p)*price+pair))
    if p % 4:
        d = ceil((R(p*p, 2)-2-2*first-(2*j+9)*p)/8)
        value = min(value, ceil((2*s-R(8*(j+1)**2, s))*d))
    return max(value, base)


def polynomial(k, m, height, charges=None):
    """Sum over ordered pairs of slots and both orientations, using fractions."""
    p, q, scale = k+1, k-1, 10**6
    w = [R(height*(m+1-j), 100*m*q) for j in range(m+1)]
    s = [q-2*j for j in range(m+1)]
    c, fee = [R(0)]*(m+1), R(0)
    for j in range(1, m+1):
        g = isqrt(2*((p-2*j)*s[j]-4*j*j)*scale**2)
        c[j] += 4*w[j]*(R(g, scale)-p-R(10, 3))
        fee += 4*w[j]*R(2*s[j]*slow_missing(k, j), 3)
        for i in range(1, m+1):
            a, b = min(i, j), max(i, j)
            c[b] -= 2*w[i]*w[j]*s[a]*(q if a == b else 1)
            left, right = ((2*a*s[a], 2*s[b]*(ceil(R(k*k, k-a))-k))
                           if charges is None else charges[a, b])
            c[b] -= 2*w[i]*w[j]*(s[a]+left)
            c[a] -= 2*w[i]*w[j]*right
    for j in range(m, 0, -1):
        c[j-1] += min(c[j], 0)
        c[j] = max(c[j], 0)
    return c, fee


def compare(k, bounds=None, height=None, parts=1024, charges=None):
    p, q, t = k+1, k-1, k*(k-1)
    if bounds is None:
        m, height = parameters(k)
        bounds = [band(k, j) for j in range(m+1)]
        require(bounds == [strip(k, j) for j in range(m+1)])
        hi = min(p*q*q, 2*min(triangular(k, l) for l in range(1, isqrt(k)+2)))
    else:
        m, hi = len(bounds)-1, p*q*q
    lo = bounds[0]
    if lo > hi:
        return lo-hi
    c, fee = polynomial(k, m, height, charges)
    actual, charge, den = projection(k, m, height, charges)
    require(charge == fee*den and all(a == b*den for a, b in zip(actual, c)))
    width = ceil(R(hi-lo+1, parts))
    best = None
    for l in range(lo, hi+1, width):
        r = min(l+width-1, hi)
        v = p-l//(q*q)
        L = ceil(R(r, q))+2
        V = L+2
        alpha, beta = R(2, 3), R(1, 6)
        bound = (-4*beta*l+alpha*alpha*(2*(q-1)*V+20*k)+4*beta*beta*q*V
                 +4*alpha*beta*(6*L+2*V)+4*alpha*(2*k+L)+4*beta*(2*k+2*L))
        h = root(t)+root(V)+root(v)
        z = next((d for d in range(2, p//16) if
                  16*d*d*(d+1)*h*h >= k*k*p*v), p//16)
        cost = ceil(bound)+ceil(k*(R(p, 2*z)-R(7, 8))*v)+ceil(R(4*k*p*p, q*q))
        cost += ceil(R(4*z*(z-1)*h*h, k))+8*root(t*p)
        score = c[0]*r-fee
        for j in range(1, m+1):
            score += c[j]*max(bounds[j], l-8*p*j*(q-2*j))
        candidate = (score-cost)*den
        best = candidate if best is None else min(best, candidate)
    return best


if __name__ == "__main__":
    print("Parity checks", cycles())
    for k in (23, 31, 51, 125, 253, 255):
        edges(k, min(11, (k+1)//4-1))
    print("Reverse incidences passed")
    for k in range(191, 386, 2):
        require(compare(k) == gap(k), k)
    print("All 98 comparisons reproduced with fractions")
