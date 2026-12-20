"""Checks for the two-column argument, including a second rational evaluation."""

from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import ceil, floor, isqrt
from random import Random

from cap import tests
from large import require
from twin import gap, upper, lower


def boundary(k, rng):
    """Verify both signed shift identities without assuming avoidance."""
    n, q = k*k, k-1
    word = rng.choices((-1, 1), k=n)
    windows = []
    ends = []
    for f in (word, word[::-1]):
        for d in range(1, k):
            windows += [f[a:a+(k+1)*d:d] for a in range(n-k*d)]
            ends += [f[a:a+k*d:d] for a in range(d)]
    require(len(windows) == n*q and len(ends) == k*q)
    def dot(rows, i, j):
        return sum(row[i]*row[j] for row in rows)
    t = [[dot(windows, i, j) for j in range(k+1)] for i in range(k+1)]
    y = [[dot(ends, i, j) for j in range(k)] for i in range(k)]
    for i in range(k):
        require(sum(t[i+1])-sum(t[i]) == t[0][i+1]-t[0][k-i]
                +sum(y[q-i])-sum(y[i]), k, i)
        for j in range(k):
            require(t[i+1][j+1]-t[i][j] == y[q-i][q-j]-y[i][j], k, i, j)


def cycles(p):
    """Average two change vectors, then truncate. Include every transversal."""
    h = p//2
    rotations = set()
    for word in product((-1, 1), repeat=p-1):
        col = (1,)+word
        rotations.add(tuple(sum(a != b for a, b in zip(col, col[d:]+col[:d]))
                            for d in range(p)))
    count = 0
    rules = list(tests(p))
    for a, b in combinations_with_replacement(rotations, 2):
        x = [(l+r)//2 for l, r in zip(a, b)]
        total = sum(x)
        cap = [min(2*v, p) for v in x]
        for initial, late in rules:
            volume = sum(cap[d] for d in initial)
            if h % 2:
                target = 2*sum(x[d] for d in initial)+sum(x[d] for d in late)
                require(3*volume >= total or 8*total-p*p <= 6*target, p, a, b, initial)
            else:
                require(2*volume >= total, p, a, b, initial)
            count += 1
    return count


def paired(p):
    """Check all allowable pairs of counts in the smaller strips."""
    for j in range(p//4):
        s = p-2-2*j
        for a in range(s+1):
            for b in range(max(0, a-2*j-2), min(a, s-a)+1):
                m = a+b
                variance = 4*(a*(s-a)+b*(s-b))
                require(2*p*variance >= ((4*s-p)*p-16*(j+1)**2)*min(2*m, p))
                require(s*variance >= (2*s*s-8*(j+1)**2)*m)


def corners():
    for a, b, y, z, r in product((-1, 1), repeat=5):
        if a == b or abs(r+a-y) != 1 or abs(r+b-z) != 1:
            continue
        bad = (r+a-y != a)+(r+b-z != b)
        require(4*bad <= (a-b)*(y-z), a, b, y, z, r)


def sites(p, cuts, rng):
    h = p//2
    half = tuple(rng.choices((-1, 1), k=h))
    w = half+tuple(-x for x in half)
    words = {b: tuple(rng.choices((-1, 1), k=p)) for b in (0, h)}
    for j in cuts:
        for late in (False, True):
            if late and (p % 3 == 0 or h % 2 == 0):
                continue
            pad = 3 if late else 1
            targets = [d for d in range(p) if (w[d] == w[2*d % p]) == late
                       and (not late or w[2*d % p] != w[4*d % p])]
            for b in (0, h):
                g = words[b]
                end = p-2-j-int(b != 0)
                cache = set()
                for d in targets:
                    skipped = 0
                    for i in range(p):
                        v = (i-d) % p
                        if g[i] != w[(d+b) % p] or g[v] == g[i]:
                            continue
                        if not (j+pad <= i <= end-pad and j <= v <= end):
                            skipped += 1
                    require(skipped <= p-(end-j+1)+2*pad)
                    # Inspect every surviving pair, regardless of its signs.
                    for i in range(j+pad, end-pad+1):
                        v = (i-d) % p
                        if v == i or not j <= v <= end:
                            continue
                        for t in range(1, 5 if late else 3):
                            far = (t == 1 or (t == 2 and late) or
                                   (t == 3 and w[d] == w[3*d % p]))
                            x = b+p*(i if far else v)+t*(i-v)
                            require(j*p <= x < (p-2-j)*p, p, b, j, t, i, v)
                            require((t, x) not in cache, p, b, j, t, i, v)
                            cache.add((t, x))


def triangular(k, length):
    n, t = k*k, k*(k-1)
    weights = list(range(length, 0, -1))
    a = sum(weights)
    value = n*(k-1)*sum(v*v for v in weights)
    value -= t*weights[0]**2
    for i in range(1, length):
        value += 2*a*weights[i]*(2*t*i-t)
        tail = sum(weights[i:])
        pairs = sum(weights[j]*weights[j-i] for j in range(i, length))
        value += 2*t*tail**2+4*n*(a*tail-pairs)
    return value//(a*a)


def rational_strip(k, j):
    p, h, s = k+1, (k+1)//2, k-1-2*j
    bounds = [2*s*s-4*((1+j)**2+(2+j)**2)]
    for r in range(3, h+1, 2):
        if p % r == 0:
            bounds.append((p//r)*(s*s-(2*r*(j+1))**2))
            break
    total = F(p*p-2, 2)
    slope = 2*s-h-F(8*(j+1)**2, p)
    first, late = (2*j+5)*p, (2*j+9)*p
    if h % 2 == 0:
        bounds.append(slope*ceil((total/2-2*first)/3))
    elif p % 3:
        cap = ceil((total/3-2*first)/2)
        direct = ceil(((8*total-p*p)/6-2*first-late)/8)
        bounds.append(min(slope*cap, (2*s-F(8*(j+1)**2, s))*direct))
    return ceil(max(bounds))


def rational_gap(k):
    p, q, scale = k+1, k-1, 10**6
    best = min(upper(k, length) for length in range(1, isqrt(k)+2))
    prev = result = 0
    for j in range(p//4):
        s = q-2*j
        rate = F(isqrt(2*p*s*scale**2), scale)-p-2*j
        weight = F(floor((rate-prev)*scale/s), q*scale)
        if weight <= 0:
            break
        w = rational_strip(k, j)
        require(w == lower(k, j), k, j)
        result += w*weight*(2*(rate-prev)-q*s*weight)
        prev += F(ceil(scale*s*weight), scale)
    require(q*scale**2*(result-2*best) == gap(k), k)


if __name__ == "__main__":
    rng = Random(176)
    corners()
    for k in (3, 5, 7, 9, 15, 21):
        boundary(k, rng)
    print("Cyclic comparisons", sum(cycles(p) for p in (4, 6, 8, 10, 12)))
    for p in range(8, 130, 2):
        paired(p)
        sites(p, range(p//4), rng)
    for p in (214, 254, 256, 514, 676, 818):
        sites(p, (0, p//41, p//14), rng)
    print("Grid, strip and cost checks passed")
    for k in range(31, 1940, 2):
        for length in {1, 2, isqrt(k)//2, isqrt(k)+1}:
            require(upper(k, length) == triangular(k, length), k, length)
        rational_gap(k)
    print("All 955 finite comparisons reproduced with fractions")
