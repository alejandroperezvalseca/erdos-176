"""Cross-check charges and sectors against explicit pairs and a forward recursion."""

from fractions import Fraction
from math import floor
from random import Random

import charges as C
from large import require
from layers_audit import edges
from layers import edge_count


def endpoints(k):
    """Test the exact identity on a deterministic, column-balanced sign array."""
    p, q = k+1, k-1
    rng = Random(k)
    f = [0]*(k*k)
    for t in range(k):
        column = [1]*(q//2)+[-1]*(q//2)+[rng.choice((-1, 1))]
        rng.shuffle(column)
        f[t::k] = column
    V = [sum(f[b:p*q:p]) for b in range(p)]
    X = [q*f[x]-V[x%p] for x in range(p*q)]+[0]
    W = sum(q*q-t*t for t in V)
    totals = [sum(X[t::k]) for t in range(k)]
    require(sum(v*v for v in X) == q*W)
    require(max(map(abs, totals)) <= 6*k)
    direct = sum((X[x]+X[y])**2 for x in range(k*k)
                 for y in range(x%k, k*k, k) if x != y)
    require(direct == 2*q*(q-1)*W+2*sum(t*t for t in totals))
    return k*k*q


def affine(k):
    """Reconstruct the original cost and subtract the endpoint discount."""
    p, q = k+1, k-1
    u, _, d = C.setting(k)
    A, B = sum(u), 1000
    P = sum(z*z for z in u)
    Q = sum(min(i,j)*x*y for i,x in enumerate(u) for j,y in enumerate(u))
    T = sum(i*x for i,x in enumerate(u))
    moments = ((10000, 9195918, 224177904, 48738) if k <= 101 else
               (10001, 5624665, 397439568, 80032))
    require((A, P, Q, T) == moments)
    F, G = d*k*(A*B)**2, 6*d*(A*q)**2

    def value(w):
        E = p*q*q-w
        row = (k*k+4*k+8)*q*q+3*q*w
        shift = d*d*row+2*p*Q*E+8*(p*T)**2+8*d*A*q*q*(p+q)
        mass = q*((2*p*P-4*A*A)*E+16*p*p*A*A)
        start = 36*A*shift+d*(4*A*A*q*(3*q+83)*w+9*mass)
        require(start == C.price(k, w))
        cap = floor(Fraction(k*k*(480+3*q), 18))
        old = k*B*B*start-F*q*((2*q+90)*w-48*p*q-96*cap)
        return old-9*F*(8*q*w-2*k*(6*k)**2)

    U = value(0)
    Z = value(1)-U
    require(value(p*q*q) == U+p*q*q*Z)
    require(C.affine(k) == (G, F, U, Z))
    return G, F, U, Z


def column_cost(k, j, t, v, G, F, Z):
    """Evaluate the inequality before collecting polynomial coefficients."""
    q, a, B = k-1, k-3, 1000
    s = q-2*j
    W = s*s-t*t
    E8 = 4*(s-t)*((s+t)**2-2*(s+2)*t-8*j*j)-16*j*W
    value = a*G*k*B*v[j]*(3*E8-48*W)
    if j == 1:
        value += k*(3*a*F*q*(4*(q-4)*W-E8)-(a-2)*Z*W)
    norm = k*s*W*v[j]*v[j]
    for i in range(1, 11):
        x, y = sorted((i, j))
        coeff = v[i]*v[j]*(q-2*i)
        norm += 4*x*coeff*W
        for reverse in (False, True):
            if (reverse and j == x) or (not reverse and j == y):
                refund = max(0, x*s-edge_count(k, x, y, reverse))
                norm -= (2 if i == j else 4)*coeff*refund*(s-t)
    return value-12*a*G*norm


def odd_blocks(k, j, D):
    """Count complete blocks in each class and check their columns and disjointness."""
    p, q = k+1, k-1
    require(p % D == 0 and p//D % 2 == 1 and D % 4 == 0)
    visited = set()
    required = 0
    for b in range(1, D, 2):
        for start in range(p*j+b, p*(q-j), D*p):
            block = range(start, start+D*p, D)
            if block[-1] >= p*(q-j):
                break
            residue = [x % p for x in block]
            require(set(residue) == set(range(b, p, D)))
            require(all(residue.count(y) == D for y in set(residue)))
            require(visited.isdisjoint(block))
            visited.update(block)
            required += (D-2)//2
    require(len(visited) == (D//2)*((q-2*j)//D)*p)
    return required


def cubic():
    p, count = 158, 0
    for j in range(11):
        b, c = 2*max(3, j+1)+4, 2*j+10
        bound = C.tariff(p-1, "tilted", j, 0)[1]+2*p
        for g in range(p//2, p+1):
            # Eliminate z from e+(2g-p)z <= P+bp and T <= e+pz+2P+cp.
            T = Fraction(p*p-4, 2)
            e = (2*T-g*g)/4
            lower = (p*(e-b*p)+(2*g-p)*(T-e-c*p))/(4*g-p)
            require(lower >= bound)
            count += 1
    return count


def audit(k, case):
    p, h, a, q = k+1, (k+1)//2, k-3, k-1
    G, F, U, Z = affine(k)
    v = C.setting(k)[1]
    weights = (0, *C.WEIGHTS["brief" if k <= 101 else case], *([0]*10))
    total = -k*a*(U+8*p*a*Z)
    previous = [0]*(p+1)
    bound = [0]*(p+1)
    pairs = 0
    for j in range(1, 11):
        s, r, t = q-2*j, 2*j+2, max(3, j+1)
        prices = [column_cost(k, j, z, v, G, F, Z) for z in range(s+1)]
        require(all(x == C.score(k, j, z) for z, x in enumerate(prices)))
        if case == "odd":
            d = 1
            added = 16*odd_blocks(k, j, 8)
            Y = (6*(p*p-4)-(48*(t+j+3)+24)*p)//4+added
        elif case == "light":
            d = s*(2*s-p)
            Y = d*(p*p-8-(9*(t+j+3)+4)*p)-9*(t-j)*((2*s-p)*p*r+2*s*s)
        elif case == "tilted":
            d = 1
            Y = floor(Fraction(3*p*p+(10-12*(2*t+4)-4*(2*j+10))*p, 20))-2*p
        else:
            d = p
            Y = (p//case)*(s-case*r)*(s+case*r)-2*s*s
        require(C.tariff(k, case, j, 0) == (0, Y, d))
        mul = floor(Fraction(a*k*U*weights[j], 10**6*p*p*d))
        require(mul == C.multiplier(k, case, j))
        exact = [None]*(p+1)
        for x in range(h+1):
            for y in range(max(0, x-r), min(h, x+r)+1):
                m = x+y
                pay = 2*s*s-(s-2*x)**2-(s-2*y)**2+2*(x-y)**2
                if case == "light":
                    pay = d*(12*min(m, h)+2*min(3*m, p))+9*(t-j)*pay
                if case == "odd":
                    one = 16*m+32*min(m, h)
                    shared = 16*m+32*min(m, p//4)
                    pay = max(one+2*shared, one+64*(x+y))//4
                if case == "tilted":
                    pay = min(4*m, 2*(m+r), 2*p)
                    require(pay >= 4*max(x, y))
                require(pay == C.tariff(k, case, j, m)[0])
                cost = prices[abs(s-2*x)]+prices[abs(s-2*y)]-mul*pay
                exact[m] = cost if exact[m] is None else min(exact[m], cost)
                pairs += 1
        lower = list(C.columns(k, case, j))
        require(len(lower) == p+1 and all(lo <= hi for lo, hi in zip(lower, exact)))
        previous = [x+min(previous[m:m+5]) for m, x in enumerate(exact)]
        bound = [x+min(bound[m:m+5]) for m, x in enumerate(lower)]
        gap = max(0, k-(j+1)**2)
        loss = k*a*G*1000*v[j]*16*s*(2*sum(range(gap+1))//(j+1))
        require(loss == C.coefficients(k, j)[3])
        total += min(prices[:r+1])+min(prices[:r+3])+mul*Y-loss
    require(min(bound) == min(previous) == 0)
    require(total == C.compare(k, case) and total > 0)
    return pairs


def coverage():
    samples = {k for k, _ in C.CHECKS}
    require(len(samples) == 14)
    for r, threshold in ((3, 95), (5, 129), (7, 153)):
        for k in range(threshold, 158, 2):
            if (k+1) % r == 0:
                require(k in samples or k in (149, 155))
    missing = sorted(set(range(3, 158, 2))-samples-{149, 155})
    require(missing == list(range(3, 95, 2))+
            [97, 99, 103, 105, 109, 111, 115, 117, 121, 123, 127,
             133, 135, 141, 145, 147])
    return len(missing)


def main():
    samples = sorted({k for k, _ in C.CHECKS})
    print(cubic(), "cubic comparisons")
    print(sum(endpoints(k) for k in samples), "ordered endpoint pairs")
    print(sum(edges(k, i, j) for k in samples for j in range(1, 11)
              for i in range(1, j+1)), "column omission bounds")
    print(sum(audit(k, branch) for k, branch in C.CHECKS), "ordered error pairs")
    print(len(C.CHECKS), "strict integer comparisons")
    print(coverage(), "matrix lengths in the universal proof")


if __name__ == "__main__":
    main()
