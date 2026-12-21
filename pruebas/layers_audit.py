"""Independent finite tests for notes/layers.md. Run from the repository root."""

from fractions import Fraction
from math import floor

import layers as L
from bias import coverage, direct
from large import require
from projection import A, price
from square_audit import original


def edges(k, i, j):
    """Count steps at each site by intersecting the two exact intervals."""
    p, q, r, gap = k+1, k-1, i+j, k-i-j
    checks = 0
    for reverse in (False, True):
        depth, other = (i, j) if reverse else (j, i)
        edge = p*i-r if reverse else p*i+1
        limit = 2*sum(1 for t in range(i) for row in range(depth, q-depth)
                      if r*row+gap*t < edge)
        require(limit <= L.edge_count(k, i, j, reverse))
        for b in range(p):
            total = 0
            for row in range(depth, q-depth):
                x = p*row+b
                # Both intervals include d = 0.
                a, u = -(x//k), q-x//k
                c, v = -((x-p*other)//gap), (p*(q-other)-1-x)//gap
                intersection = min(u, v)-max(a, c)+1
                hits = (v-c+1 if reverse else k)-intersection
                require(0 <= hits <= i)
                total += hits
            require(total <= limit)
            checks += 1
    return checks


def direct_cost(k, j, t, v):
    """Reassemble the scalar comparison before collecting like powers of t."""
    p, q, a = k+1, k-1, k-3
    s, C, B = q-2*j, L.C, L.B
    W = s*s-t*t
    E8 = 4*(s-t)*((s+t)**2-2*(s+2)*t-8*j*j)-16*j*W
    G, F = 6*C*(A*q)**2, B*B*k*C*A*A
    Z = k*B*B*(price(k, 1, C)-price(k, 0, C))-F*q*(2*q+90)
    value = a*G*k*B*v[j]*(3*E8-48*W)
    if j == 1:
        value += k*(3*a*F*q*(4*(q-4)*W-E8)-(a-2)*Z*W)
    norm = k*s*W*v[j]*v[j]
    for i in L.INDICES:
        x, y = sorted((i, j))
        coeff = v[i]*v[j]*(q-2*i)
        norm += 4*x*coeff*W
        for reverse in (False, True):
            if (reverse and j == x) or (not reverse and j == y):
                refund = max(0, x*s-L.edge_count(k, x, y, reverse))
                norm -= (2 if i == j else 4)*coeff*refund*(s-t)
    return value-12*a*G*norm


def audit(k):
    p, h, a, q = k+1, (k+1)//2, k-3, k-1
    v, weights = (L.ODD, L.TWO) if h % 2 else (L.EVEN, L.FOUR)
    check_count = sum(edges(k, i, j) for j in L.INDICES for i in range(1, j+1))
    G, F, U, Z = L.affine(k)
    cases = L.compare(k)
    total = {c: -k*a*(U+8*p*a*Z) for c in cases}
    require(U == k*L.B**2*price(k, 0, L.C)+F*q*(48*p*q+96*(k*k*(480+3*q)//18)))
    previous = [0]*(p+1)
    bound = [0]*(p+1)
    pairs = 0
    for j in L.INDICES:
        s = q-2*j
        prices = [direct_cost(k, j, t, v) for t in range(s+1)]
        require(all(x == L.score(k, j, t) for t, x in enumerate(prices)))
        mul = floor(Fraction(a*k*U*weights[j], 10**6*p*p))
        require(mul == L.coefficients(k, j)[4])
        exact = [None]*(p+1)
        for x in range(h+1):
            for y in range(max(0, x-2*j-2), min(h, x+2*j+2)+1):
                m = x+y
                if h % 2:
                    pay = 2*m*(2*s-m)
                else:
                    pay = 24*m+8*(min(4*m, p)+min(2*m, p))
                cost = prices[abs(s-2*x)]+prices[abs(s-2*y)]-mul*pay
                exact[m] = cost if exact[m] is None else min(exact[m], cost)
                pairs += 1
        lower = list(L.columns(k, j))
        require(len(lower) == p+1 and all(lo <= hi for lo, hi in zip(lower, exact)))
        # Walk from shallow strips to deep strips, reversing the Lean recursion.
        previous = [x+min(previous[m:m+5]) for m, x in enumerate(exact)]
        bound = [x+min(bound[m:m+5]) for m, x in enumerate(lower)]
        gap = max(0, k-(j+1)**2)
        loss = k*a*G*L.B*v[j]*16*s*(2*sum(range(gap+1))//(j+1))
        require(loss == L.coefficients(k, j)[3])
        if h % 2:
            direct(k, j)
        special = min(prices[:2*j+3])+min(prices[:2*j+5])
        for case in cases:
            total[case] += special+mul*L.required(k, j, case)-loss
    require(min(bound) == min(previous) == 0)
    require(total == cases)
    return check_count, pairs, len(cases)


def main():
    before = tuple(original())
    require(len(before) == 1724)
    require(tuple(k for k in before if not coverage(k)) == L.SEVEN)
    totals = [audit(k) for k in L.SEVEN]
    print(sum(x for x, _, _ in totals), "column omission bounds")
    print(sum(y for _, y, _ in totals), "ordered pairs of error counts")
    print(sum(z for _, _, z in totals), "strict integer comparisons")
    print(len(before), "original lengths covered")


if __name__ == "__main__":
    main()
