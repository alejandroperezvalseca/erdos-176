"""Cross-check the alternating-sum argument and its strip comparisons.

All cyclic tests use the signs directly. Only the polynomial parameters
are shared with the proof of the threshold in Lean.
"""

from itertools import product
from math import gcd

from interior import projection
from large import require
from odd import covered
from square_audit import original


def cycles(p):
    h = p//2
    require(p == 2*h and h % 2)
    even = set(range(0, p, 2))
    sheets = []
    for first in product((-1, 1), repeat=h):
        w = first + tuple(-x for x in first)
        I = {d for d in range(p) if w[d] != w[2*d % p]}
        J = {d for d in range(p) if d not in I and 2*d % p in I}
        S = (I | J)-even
        a = len(even-I)
        require(len(I) == h and len(S) >= h-a)
        if gcd(p, 3) == 1:
            for t in (1, 2, 3, 4):
                require(len({t*d % h for d in S}) == len(S))
        sheets.append((I, S, a))
    count = 0
    for G in product((-1, 1), repeat=p):
        if abs(sum(G)) > 2:
            continue
        H = tuple(x*(-1)**j for j, x in enumerate(G))
        g = abs(sum(H))
        delta = [sum(G[i] != G[i-d] for i in range(p)) for d in range(p)]
        e, T = sum(delta[::2]), sum(delta)
        require(4*e == 2*T-g*g and 2*T >= p*p-4)
        require(max(delta[::2]) <= p-g and min(delta[1::2]) >= g)
        for I, S, a in sheets:
            i = sum(delta[d] for d in I)
            Y = sum(delta[d] for d in S)
            require(i >= e+(2*g-p)*a and T <= e+Y+p*a)
            if 2*g <= p:
                V = sum(min(2*delta[d], p) for d in I)
                require(e <= V and 2*g*e <= (p-g)*V and 2*p*p-18 <= 9*V)
            count += 1
    return count


def cubic():
    count = 0
    for p in (260, 261, 401, 735, 980, 1010, 1011, 2059, 5840):
        for g in range((p+1)//2, p+1):
            # Lower bound for 2(8g-2p)D before adding 8p to D.
            f = (p-g)*(p*p-g*g-4)+(2*g-p)*(p*p-4)
            lower = f-40*p*p-44*p*(2*g-p)
            m = 8*g-2*p
            x = 4*g-3*p
            slack = 8*(20*lower+(320*p-3*p*p)*m)
            require(slack == (10*g-5*p)*x*x+10*p*(x+80)**2+
                    (3*p-2*g)*p*p+320*p*p-64000*p-640*g)
            require(slack > 0, p, g)
            count += 1
    return count


def coverage(k):
    return k >= 1006 or (k % 4 == 3 and k >= 894) or covered(k)


if __name__ == "__main__":
    print("Cyclic comparisons", sum(cycles(p) for p in (2, 6, 10, 14)))
    print("Cubic comparisons", cubic())
    for row in ((1011, 109, 22, 9, 309, 42, 14, 1),
                (980, 323, 92, 20, 299, 29, 14, 3)):
        print("Threshold and quadratic coefficients", row[0], *projection(*row))
    require(covered(1009))
    cases = tuple(original())
    print("Formal range among the original cases", sum(map(coverage, cases)), "of", len(cases))
