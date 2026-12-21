"""Audit the endpoint transfer and the projections in notes/coupling.md."""

from fractions import Fraction as R
from math import isqrt

from large import require
from projection import A, floor, price
from quartets import price as quartets
from restore import gain
from square_audit import original
from truncation import coverage as earlier, price as diagonal


TESTS = (
    (159, 10, 32, 2550, 5),
    (181, 10, 33, 2900, 7),
    (205, 11, 33, 3000, "main"),
    (205, 11, 33, 2950, "shifted"),
    (205, 9, 36, 2900, "light"),
    (207, 10, 35, 2900, "even"),
    (211, 10, 35, 2950, "even"),
    (213, 11, 34, 3050, "main"),
    (213, 11, 34, 3050, "shifted"),
    (213, 10, 35, 3000, "light"),
    (217, 11, 34, 3100, "main"),
    (217, 11, 34, 3050, "shifted"),
    (217, 10, 35, 3000, "light"),
)


def bound(k, j, case):
    if case == "even":
        return quartets(k, j, case)
    if isinstance(case, int):
        return floor(k, j, case)
    return diagonal(k, j, case)


def check(k, M, t, C, case, floor_fn=bound, weights=None):
    """Integer comparison, followed by direct minimization over the trimmed variance."""
    p, q, a = k+1, k-1, k-3
    B = 100*(M-1)
    v = [0]+[t*(M-j) for j in range(1, M)] if weights is None else weights
    require(len(v) == M and v[0] == 0 and min(v) >= 0)
    require(k % 2 == 1 and 64 <= k and 8*M <= p and 1 < M)
    require(B*k <= 6*q*v[1])
    S = 6*C*A*A*q*q
    F = B*B*k*C*A*A
    cap = k*k*(480+3*q)//18
    u, z = -q*(48*p*q+96*cap), q*(2*q+90)
    U = B*B*k*price(k, 0, C)-F*u
    Z = B*B*k*(price(k, 1, C)-price(k, 0, C))-F*z
    require(Z >= 0)
    d = floor_fn(k, 0, case)[1]
    require(d > 0)
    excess = -d*(a*U+8*Z*p*a*a)
    rows = []
    for j in range(M):
        b, den = floor_fn(k, j, case)
        require(den == d)
        c0, n = gain(k, j, v, B)
        c = S*(c0+8*B*v[j])
        if j == 1:
            w = isqrt(128*(p*q-4*k))-8*p
            c += 3*F*q*(4*(k-5)-w)
        coefficient = a*c-(Z*(a-2) if j == 1 else 0)
        require(coefficient >= 0)
        excess += coefficient*b-d*a*S*n
        rows.append((R(b,d), c, S*n))
    require(excess > 0)

    def margin(W):
        total = -B*B*k*price(k, W, C)+F*(u+z*W)
        for j, (low, c, n) in enumerate(rows):
            if j == 1:
                low = max(low, R(a*W-8*p*a*a, a-2))
            total += c*low-n
        return total

    switch = R((a-2)*rows[1][0]+8*p*a*a, a)
    require(0 <= switch <= p*q*q)
    optimum = min(map(margin, (0, switch, p*q*q)))
    require(excess == d*a*optimum)
    return excess


def check_trim(k):
    """Exhaust the possible column sums and all signs on the two deleted rows."""
    s = k-3
    count = 0
    for v in range(-s, s+1, 2):
        for d in (-2, 0, 2):
            h = v+d
            for a in (2, max(2,s//2), s, s+1):
                diff = (a-2)*(s*s-v*v)+2*(s+a)**2-a*((s+2)**2-h*h)
                require(2*diff == (2*v+a*d)**2+a*(a-2)*(4-d*d))
                require(diff >= 0)
                count += 1
    return count


def coverage(k):
    return earlier(k) or k >= 202 or k in (159, 181)


def main():
    for k, M, t, C, case in TESTS:
        print(k, case, check(k, M, t, C, case))
    print("Trim checks", sum(check_trim(k) for k in sorted({s[0] for s in TESTS})))
    candidates = tuple(original())
    extra = tuple(k for k in candidates if coverage(k) and not earlier(k))
    print("New lengths", *extra)
    missing = tuple(k for k in candidates if not coverage(k))
    print("Outside this analytic proof", *missing)
    require(extra == (159, 181, 205, 207, 211, 213, 217))
    require(missing == (163, 165, 171, 175, 177, 183, 187, 193, 201))


if __name__ == "__main__":
    main()
