"""Integer audit for the residual projection and its uniform cutoffs.

The Lean proofs do not read this file. This version computes the cost
of the overlap by summing squared tail weights and the base variances
from the unsimplified grid inequalities.
"""

from itertools import product

from large import require
from square_audit import original


# K, M, L, denominator of the strip estimate, type
CASES = (
    (488, 25, 10, 8, "even"),
    (549, 25, 11, 9, "light"),
    (552, 17, 12, 20, "heavy"),
    (182, 12, 6, 3, "divisor"),
    (248, 16, 7, 5, "divisor"),
    (320, 20, 8, 7, "divisor"),
    (490, 20, 10, 11, "divisor"),
)


def base(k, j, d, kind):
    p, s = k+1, k-1-2*j
    if kind == "divisor":
        return k*(s*s-(2*d*(j+1))**2)
    require(4*(2*j+2) <= p)
    pre = p-2*(2*j+2)
    if kind == "even":
        return pre*(k*k-1-4*(4*j+24)*p)
    if kind == "light":
        return pre*(p*p-9-9*(2*j+12)*p)
    require(kind == "heavy")
    return pre*(3*p*p-40*(8+2*j)*p)


def parameters(L):
    weights = list(range(L, 0, -1))
    A, P = sum(weights), sum(u*u for u in weights)
    Q = sum(sum(weights[t:]) for t in range(1, L))
    R = sum(sum(weights[t:])**2 for t in range(1, L))
    require(R == sum(a*b*min(i, j) for i, a in enumerate(weights)
                     for j, b in enumerate(weights)))
    return A, P, Q, R


def compare(K, M, L, d, kind):
    require(288*M+560 <= 31*K and 2*L <= K+1 and K >= 70)
    A, P, Q, R = parameters(L)
    total = 0
    for j in range(M):
        u = max(0, L-j)
        value = base(K, j, d, kind)
        fee = (174*K - 16*(54+168*j))*A - 384*K*u
        require(fee >= 0 and value >= 0)
        total += fee*value
        for k in (*range(K, K+129), 10**4, 10**12):
            z = 5*k//16-8
            w = 3*k+z-28*j
            require((8*(k+1)+w+16*j)**2 <= 128*(k+1)*(k-1-2*j))
            require(k*fee <= 16*K*((6*w-9*k)*A-24*(k-1)*u))
            require(k**3*value <= K**3*base(k, j, d, kind))
    gap = A*total-512*d*K**3*(K*P+4*R+16*A*Q)
    require(gap > 0, kind, K, gap)
    return A, P, Q, R, gap


def off_row():
    """All placements of the omitted step in short balanced rows."""
    count = 0
    for k in range(3, 14, 2):
        for row in product((-1, 1), repeat=k):
            s = sum(row)
            if abs(s) != 1:
                continue
            for x in row:
                require(x*(s-x) <= 0)
                count += 1
    return count


def endpoints():
    """Pointwise expansion before the drift and twin estimates."""
    count = 0
    for k in range(3, 14, 2):
        for row in product((-1, 1), repeat=k+1):
            Z = sum(row)
            if max(abs(Z-row[0]), abs(Z-row[-1])) != 1:
                continue
            for L in range(1, (k+1)//2+1):
                X = [row[i]+row[k-i] for i in range(L)]
                A = L*(L+1)//2
                U = sum(x*(L-i) for i, x in enumerate(X))
                B = sum(Z*(L-i)*(x-X[0]) for i, x in enumerate(X))
                require((2*A*Z-U)**2 == U*U-4*A*B)
                count += 1
    return count


def coverage(k):
    return (k % 2 == 0 or k >= 542 or (k % 4 == 3 and k >= 488) or
            any(k >= K and (k+1) % r == 0 for K, _, _, r, kind in CASES
                if kind == "divisor"))


if __name__ == "__main__":
    print("Omitted steps", off_row())
    print("Symmetric endpoint expansions", endpoints())
    for row in CASES:
        print("K, A, P, Q, R, gap", row[0], *compare(*row))
    require(546 % 3 == 0 and 550 % 5 == 0)
    cases = tuple(original())
    count = sum(map(coverage, cases))
    require((count, len(cases)) == (1627, 1724))
    print("Formal range among the original cases", count, "of", len(cases))
