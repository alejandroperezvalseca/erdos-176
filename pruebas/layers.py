"""Integer comparison for the seven lengths in notes/layers.md."""

from functools import lru_cache

from bias import tight
from large import require
from projection import A, price

SEVEN = (163, 165, 171, 175, 177, 183, 187)
C, B = 2900, 1000
INDICES = range(1, 11)
EVEN = (0, 380, 348, 312, 276, 239, 186, 154, 117, 87, 47)
ODD = (0, 365, 333, 295, 258, 222, 182, 159, 136, 115, 94)
FOUR = (0, 28333, 289702, 160482, 196740, 79715, 22332, 0, 0, 0, 0)
TWO = (0, 3599, 32480, 23288, 17275, 14530, 6889, 0, 0, 0, 0)


def edge_count(k, i, j, reverse):
    """Bound the sum over one column, with 1 <= i <= j."""
    require(1 <= i <= j and 4*(j+1) <= k+1)
    p, r = k+1, i+j
    g = k-r
    depth, height = (i, p*i-r) if reverse else (j, p*i+1)
    return 2*sum(max(0, (height+r-1-g*t)//r-depth) for t in range(i))


def norm(k, j, v):
    q = k-1
    s = q-2*j
    diagonal = k*s*v[j]
    credit = 0
    for i in INDICES:
        x, y = sorted((i, j))
        weight = (q-2*i)*v[i]
        diagonal += 4*x*weight
        for reverse in (False, True):
            if (reverse and i < j) or (not reverse and i > j):
                continue
            gain = max(0, x*s-edge_count(k, x, y, reverse))
            credit += (2 if i == j else 4)*weight*gain
    return v[j]*diagonal, v[j]*credit


@lru_cache(None)
def affine(k):
    p, q = k+1, k-1
    scale = 6*C*A*A*q*q
    factor = B*B*k*C*A*A
    cap = k*k*(480+3*q)//18
    start = B*B*k*price(k, 0, C)+factor*q*(48*p*q+96*cap)
    slope = B*B*k*(price(k, 1, C)-price(k, 0, C))-factor*q*(2*q+90)
    require(min(start, slope) >= 0)
    return scale, factor, start, slope


@lru_cache(None)
def coefficients(k, j):
    p, q, a = k+1, k-1, k-3
    scale, factor, start, slope = affine(k)
    v, weights = (EVEN, FOUR) if k % 4 == 3 else (ODD, TWO)
    require(3*q*v[1] >= B*k and min(v) >= 0 and max(v) <= B)
    cost, credit = norm(k, j, v)
    vcost = -a*scale*(48*k*B*v[j]+12*cost)
    gain = 3*k*a*scale*B*v[j]
    if j == 1:
        vcost += 12*factor*q*(q-4)*a*k-(a-2)*slope*k
        gain -= 3*k*a*factor*q
    require(gain >= 0)
    cap = max(0, k-(j+1)**2)
    loss = 16*(q-2*j)*(cap*(cap+1)//(j+1))
    multiplier = a*k*start*weights[j]//(10**6*p*p)
    return vcost, gain, 12*a*scale*credit, k*a*scale*B*v[j]*loss, multiplier


def score(k, j, t):
    """One column with absolute sum t."""
    b, g, r, _, _ = coefficients(k, j)
    s = k-1-2*j
    variance = s*s-t*t
    signal = 4*(s-t)*(s*s+t*t-4*t-8*j*j)-16*j*variance
    return b*variance+g*signal+r*(s-t)


def due(k, j, m):
    p, s = k+1, k-1-2*j
    if k % 4 == 3:
        return 2*(12*m+4*min(2*m, p)+4*min(4*m, p))
    return 2*m*(2*s-m)


def required(k, j, case):
    p, s = k+1, k-1-2*j
    if case == "even":
        return 3*(p*p-4)-24*(max(3, j+1)+j+3)*p-12*p
    b, d = tight(k, j, case)
    return b//d-2*s*s


def columns(k, j):
    """One lower bound for each total pair error m, as in the Lean check."""
    s, a = k-1-2*j, 2*j+2
    b, g, _, _, multiplier = coefficients(k, j)
    center = min(score(k, j, t) for t in range(2*a+1))
    for m in range(k+2):
        c = abs(s-m)
        if c < a:
            single = center
        else:
            bend = -b+16*j*g+4*g*(s+4-3*c)
            single = score(k, j, c)+min(0, bend)*min(a, m)**2
        yield 2*single-multiplier*due(k, j, m)


def compare(k):
    p, a = k+1, k-3
    _, _, start, slope = affine(k)
    required_total = k*a*(start+8*p*a*slope)
    cases = ("even",) if k % 4 == 3 else ("heavy", "bias")
    paid = {case: 0 for case in cases}
    tail = [0]*(p+1)
    for j in reversed(INDICES):
        *_, loss, multiplier = coefficients(k, j)
        required_total += loss
        special = sum(min(score(k, j, t) for t in range(limit+1))
                      for limit in (2*j+2, 2*j+4))
        for case in cases:
            paid[case] += special+multiplier*required(k, j, case)
        tail = [cost+min(tail[max(0, m-4):m+1])
                for m, cost in enumerate(columns(k, j))]
    require(min(tail) >= 0)
    result = {case: total-required_total for case, total in paid.items()}
    require(min(result.values()) > 0)
    return result


if __name__ == "__main__":
    for length in SEVEN:
        for branch, excess in compare(length).items():
            print(length, branch, excess)
