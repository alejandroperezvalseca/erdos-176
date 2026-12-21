"""Exact integer checks for the comparisons in notes/charges.md and notes/sectors.md."""

from functools import lru_cache

from large import require
from layers import B, INDICES, norm

DIVISORS = {
    3: (95, 101, 107, 113, 119, 125, 131, 137, 143),
    5: (129, 139),
    7: (153,),
}
CHECKS = sorted((k, r) for r, group in DIVISORS.items() for k in group)
CHECKS += [(151, "odd"), (157, "light"), (157, "tilted")]

NORMAL = (
    (1053, 942, 844, 755, 676, 606, 543, 486, 436, 390, 350, 314, 282, 253,
     227, 204, 184, 166, 150, 136, 123, 112, 102, 94, 87, 81, 75, 71, 68, 65, 63, 63),
    (0, 382, 347, 305, 262, 190, 165, 141, 118, 95, 71),
    20855,
)
SECTORS = (NORMAL[0], (0, 375, 340, 303, 265, 227, 174, 139, 103, 69, 21), NORMAL[2])
BRIEF = (
    (1680, 1399, 1164, 969, 807, 672, 559, 466, 388, 323, 269, 224, 186, 155,
     129, 107, 89, 74, 62, 52, 43, 36, 30, 25, 20, 17, 14, 12, 10, 8, 6, 5),
    (0, 338, 272, 227, 184, 145, 106, 64, 14, 0, 0),
    12636,
)
WEIGHTS = {
    "odd": (65828, 513312, 364592, 207819, 187028),
    "brief": (166449, 1608236, 2659963, 570340),
    3: (0, 2107000, 3149000, 238000),
    5: (387000, 3534000, 2769000, 2996000),
    7: (727000, 4146000, 3952000, 3684000, 1491000),
    "light": (180708, 1056648, 705478, 477324, 93213),
    "tilted": (1237663, 4416122, 3644461, 2872753, 2153796, 1750376, 1289438),
}


def setting(k):
    if k == 151:
        return SECTORS
    return BRIEF if k in (95, 101) else NORMAL


def price(k, W):
    """The projection cost with the indicated 32 averaging weights."""
    p, q = k+1, k-1
    u, _, C = setting(k)
    A = sum(u)
    suffix = [sum(u[i+1:]) for i in range(len(u))]
    P, Q, T = sum(x*x for x in u), sum(x*x for x in suffix), sum(suffix)
    E = p*q*q-W
    row = (k*k+4*k+8)*q*q+3*q*W
    flux = 2*p*E*Q+8*p*p*T*T
    shift = C*C*row+flux+8*C*A*p*q*q
    mass = q*((2*p*P-4*A*A)*E+16*p*p*A*A)
    return 36*A*(shift+8*C*A*q**3)+C*(4*A*A*q*(3*q+83)*W+9*mass)


@lru_cache(None)
def affine(k):
    p, q = k+1, k-1
    u, v, C = setting(k)
    A = sum(u)
    require(min(u) >= 0 and min(v) >= 0 and max(v) <= B and 3*q*v[1] >= B*k)
    require(2*len(u) <= k and 8*len(v) <= p and k % 2 == 1)
    G = 6*C*(A*q)**2
    F = k*C*(A*B)**2
    cap = k*k*(480+3*q)//18
    start = k*B*B*price(k, 0)+F*(q*(48*p*q+96*cap)+18*k*(6*k)**2)
    slope = k*B*B*(price(k, 1)-price(k, 0))-F*q*(2*q+90+72)
    require(min(start, slope) >= 0)
    return G, F, start, slope


def tariff(k, case, j, m):
    """Return the charge, its aggregate lower bound, and the normalization."""
    p, a, t = k+1, 2*j+2, max(3, j+1)
    s, R = p-a, p-2*a
    H = 2*m*(2*s-m)
    if isinstance(case, int):
        require(case >= 3 and case % 2 == 1 and p % case == 0)
        return H, p*(s*s-(case*a)**2)//case-2*s*s, p
    if case == "odd":
        require(k == 151)
        cost = 4*m+4*min(2*m, p)+max(16*m, 8*m+4*min(4*m, p))
        floor = 3*(p*p-4)//2-12*(t+j+3)*p-6*p+192*(s//8)
        return cost, floor, 1
    require(k == 157)
    if case == "light":
        L = 6*min(2*m, p)+min(6*m, 2*p)
        floor = R*s*(p*p-8-9*(t+j+3)*p-4*p)-9*(t-j)*(p*a*R+2*s*s)
        return R*s*L+9*(t-j)*H, floor, R*s
    require(case == "tilted")
    b, c = 2*t+4, 2*j+10
    floor = (3*p*p-20*b*p+(4*(2*b-c)+10)*p)//20-2*p
    return 2*(m+min(m, a, p-m)), floor, 1


def multiplier(k, case, j):
    p = k+1
    v = WEIGHTS["brief" if k in (95, 101) else case]
    d = tariff(k, case, j, 0)[2]
    w = v[j-1] if 1 <= j <= len(v) else 0
    return k*(k-3)*affine(k)[2]*w//(10**6*p*p*d)


@lru_cache(None)
def coefficients(k, j):
    q, a = k-1, k-3
    G, F, _, slope = affine(k)
    _, v, _ = setting(k)
    cost, credit = norm(k, j, v)
    b = -a*G*(48*k*B*v[j]+12*cost)
    g = 3*k*a*G*B*v[j]
    if j == 1:
        b += 12*F*q*(q-4)*a*k-(a-2)*slope*k
        g -= 3*k*a*F*q
    require(g >= 0)
    cap = max(0, k-(j+1)**2)
    loss = 16*(q-2*j)*(cap*(cap+1)//(j+1))
    return b, g, 12*a*G*credit, k*a*G*B*v[j]*loss


def score(k, j, t):
    b, g, r, _ = coefficients(k, j)
    s = k-1-2*j
    W = s*s-t*t
    E = 4*(s-t)*(s*s+t*t-4*t-8*j*j)-16*j*W
    return b*W+g*E+r*(s-t)


def columns(k, case, j):
    """Lower bound for each pair with total m errors."""
    a, s = 2*j+2, k-1-2*j
    b, g, _, _ = coefficients(k, j)
    mul = multiplier(k, case, j)
    center = min(score(k, j, t) for t in range(2*a+1))
    for m in range(k+2):
        c = abs(s-m)
        if c < a:
            single = center
        else:
            bend = -b+16*j*g+4*g*(s+4-3*c)
            single = score(k, j, c)+min(0, bend)*min(a, m)**2
        yield 2*single-mul*tariff(k, case, j, m)[0]


def compare(k, case):
    p, a = k+1, k-3
    _, _, start, slope = affine(k)
    total = -k*a*(start+8*p*a*slope)
    tail = [0]*(p+1)
    for j in reversed(INDICES):
        special = sum(min(score(k, j, t) for t in range(limit+1))
                      for limit in (2*j+2, 2*j+4))
        total += special-coefficients(k, j)[3]
        total += multiplier(k, case, j)*tariff(k, case, j, 0)[1]
        tail = [cost+min(tail[max(0, m-4):m+1])
                for m, cost in enumerate(columns(k, case, j))]
    require(min(tail) >= 0 and total > 0)
    return total


if __name__ == "__main__":
    for length, branch in CHECKS:
        print(length, branch, compare(length, branch))
