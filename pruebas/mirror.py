"""Audit the two orientations and the integer comparisons in notes/mirror.md."""

from fractions import Fraction

from large import require
from square_audit import original
from trim import base, coverage as earlier


# Threshold, length of the endpoint ramp, number of probes, height,
# denominator in the variance estimate and integer excess.
CASES = (
    (386, 10, 17, 30, 8, 446211608370550000),
    (430, 11, 17, 31, 9, 33996785383273167840),
    (395, 11, 14, 33, 60, 155430783612070146048),
    (149, 6, 11, 23, 3, 28197326685816288),
    (215, 8, 13, 26, 5, 524040007648834560),
    (281, 9, 14, 29, 7, 1702345247855916000),
    (420, 10, 16, 32, 11, 35927416475123712000),
)


def geometry():
    left, right = 0, 0
    for k in range(3, 48, 2):
        p, n = k+1, k*k
        for j in range(p//4):
            for i in range(j+1):
                for x in range(p*j, n-1-p*j):
                    steps = range(-(x//k), k-x//k)
                    bad = sum(not p*i <= x+(k-i-j)*d < n-1-p*i for d in steps if d)
                    require(bad <= max(i, 1))
                    left += 1
            r = (k*j+k-j-1)//(k-j)
            for y in range(p*j, n-1-p*j):
                extra = sum(0 <= y+(k-j)*d < n and not 0 <= y+k*d < n
                            for d in range(1-k, k))
                require(extra <= r)
                right += 1
    return left, right


def lower(k, j, d):
    if d in (8, 9, 60):
        return base(k, j, d)
    return k*((k-1-2*j)**2-(2*d*(j+1))**2)


def compare(K, L, M, t, d, expected):
    require(70 <= K and 288*M+560 <= 31*K and 2*L <= K+1 and L <= M)
    A, B = L*(L+1)//2, 100*M
    w = [max(0, L-i) for i in range(M)]
    y = [Fraction(t*(M-i), B) for i in range(M)]
    W = [lower(K, i, d) for i in range(M)]
    P = sum(u*u for u in w)
    Q = sum(i*u for i, u in enumerate(w))
    R = sum(sum(w[i:])**2 for i in range(1, L))
    cost = K*P+4*R+16*A*Q
    # Retain the signed contributions to each W_j, ordered by the two slots.
    c = [y[j]*(A*Fraction(53*K-144-448*j, 16)-4*K*w[j]) for j in range(M)]
    for i, a in enumerate(y):
        r = (K*i+K-i-1)//(K-i)
        require(i <= r and (K-i)*(K+r) >= K*K and r == i+bool(i))
        for j in range(i, M):
            b = y[j]
            term = 4*A*a*b*(1 if i == j else 2)
            c[j] -= term*(K-1-2*j if i == j else 1)
            c[j] -= term*(1+2*max(i, 1))
            c[i] -= term*2*r

    for j in range(M):
        require(W[j] >= 0 and c[j] >= 0)
        for k in (*range(K, 2*K), 10**12):
            require(k**3*W[j] <= K**3*lower(k, j, d))
    excess = 16*B**2*(A*sum(x*w for x, w in zip(c, W))-d*K**3*cost)
    require(excess == expected > 0)
    return int(excess)


def coverage(k):
    return (k % 2 == 0 or k >= 422 or (k % 4 == 3 and k >= 376) or
            any(k >= K and (k+1) % r == 0 for K, _, _, _, r, _ in CASES[3:]))


if __name__ == "__main__":
    print("Opposite sites and extra-step counts", *geometry())
    for row in CASES:
        print("Threshold and excess", row[0], compare(*row))
    require(all(any((k+1) % d == 0 for d in (3, 5)) for k in (379, 383, 425, 429)))
    cases = tuple(original())
    count = sum(map(coverage, cases))
    require(all(coverage(k) or not earlier(k) for k in cases))
    require((count, len(cases)) == (1659, 1724))
    print("Analytically formalized among the original cases", count, "of", len(cases))
    print("New lengths", *(k for k in cases if coverage(k) and not earlier(k)))
