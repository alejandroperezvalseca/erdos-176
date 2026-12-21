"""Direct checks of the combinatorial identities used in notes/second-order.md.

The theorem concerns lengths far beyond enumeration. Here each finite identity
is tested with its own hypotheses, on smaller inputs where it can be inspected.
"""

from fractions import Fraction
from itertools import product
from random import Random

from large import require


def gap(w, d):
    return sum(x != w[(i-d) % len(w)] for i, x in enumerate(w))


def moments(w):
    """Expand every cyclic square directly, then compare the Hamming costs."""
    p = len(w)
    delta = [gap(w, d) for d in range(p)]
    # Calculate the correlation without using the discrepancy counts.
    c = [sum(w[x]*w[(x+j*d) % p] for x in range(p) for d in range(p))
         for j in range(p)]
    for J in {2, 3, p-1}:
        squares = []
        for d in range(p):
            z = sum(sum(w[(x+i*d) % p] for i in range(J))**2 for x in range(p))
            loss = sum(delta[(j*d) % p]*(J-j) for j in range(1, J))
            require(z == J*J*p-4*loss and z >= J*J*p-4*J**3*delta[d])
            squares.append(z)
        require(sum(squares) == J*p*p+2*sum(c[i]*(J-i) for i in range(1, J)))


def transitions(k, R):
    return [(y, d) for y in range(k) if y not in R for d in range(1, (k+1)//2)
            if (y-d) % k in R and (y+d) % k in R]


def partitions(k):
    """All partitions whose first three columns are mixed, and every valid m."""
    cases = 0
    for marks in product((False, True), repeat=k-3):
        R = {0, 1, 2} | {i+3 for i, bit in enumerate(marks) if bit}
        P = set(range(k))-R
        diff = [len(P ^ {(y+j) % k for y in P}) for j in range(k)]
        require(sum(diff) == 2*len(P)*len(R))
        Q = len(transitions(k, R))
        for m in range(3, min(P, default=k)+1):
            H = (k+m-1)//m
            S = [sum((2*y-z) % k in R for y in P) for z in range(m)]
            T = sum(S)
            require(T <= 2*Q and 2*k*H*16*T >= 2*len(P)*len(R)*m)
            require(max(diff[:m//2+1])*m <= 8*T)
            require(max(diff)*m <= 32*H*T)
            require(len(P)*len(R)*m <= 32*k*H*Q)
            cases += 1
    return cases


def windows(f, k, R, sigma, w):
    """Test the transition step even when the input string does not avoid."""
    p, h, n = k+1, (k+1)//2, k*(k-1)
    Q = transitions(k, R)
    pred = [w[x % p] if x % k in R else sigma[x % k] for x in range(k*p)]
    bad = {x for x in range(k*p) if pred[x] != f[x]}
    U = sum(w[b] == w[b-h] for b in range(p))

    def Z(a, d):
        require(d > 0 and a >= 0 and a+k*d < n)
        return sum(f[a:a+p*d:d])

    errors = 0
    delta = 0
    tests = 0
    observed = [set() for _ in range(6)]
    for y, d in Q:
        failed = 0
        for c in range(1, h-2):
            z = c*k+y
            pts = z-d, z, z+k*d, z+p*d
            for seen, x in zip(observed, (*pts, z-d, z+d)):
                require((x, d) not in seen and 0 <= x < n)
                seen.add((x, d))
            left, right = Z(z-d, d), Z(z+d, d)
            require(left-right == f[z-d]-f[z+p*d]+f[z]-f[z+k*d])
            fail = w[(z-d) % p] != w[z % p]
            require(not fail or left or right or bad.intersection(pts))
            failed += fail
            tests += 1
        require(gap(w, d) <= 2*failed+2*U+6)
        delta += gap(w, d)
        errors += failed
    mass = sum(abs(Z(a, d)) for d in range(1, k)
               for a in range(n-k*d) if a % k in R)
    require(errors <= 2*mass+4*k*len(bad))
    require(delta <= 4*mass+8*k*len(bad)+(6+2*U)*len(Q))
    return tests


def square(k, f, m, rng):
    """Use actual avoiding strings, with arbitrary extensions beyond the end."""
    p, q, n = k+1, k-1, k*(k-1)
    require(len(f) == n+m)
    for d in range(1, k+1):
        for a in range(len(f)-q*d):
            require(abs(sum(f[a:a+k*d:d])) == 1, k, a, d)
    f = f+[rng.choice((-1, 1)) for _ in range(k*p-len(f))]
    for s in (k, p):
        col = [sum(f[x:x+k*s:s]) for x in range(s)]
        for j in range(1, s):
            for x in range(s):
                require(abs(sum(col[(x+j*d) % s] for d in range(s))) <= 5*s)
        for g in range(1, s):
            if s % g == 0:
                require(all(abs(sum(col[z::g])) <= 5*(s//g) for z in range(g)))
    G = [sum(f[t:k*k:k]) for t in range(k)]
    e = [k*f[x]-G[x % k] for x in range(k*k)]
    omega = [(a, d) for d in range(1, k) for a in range(k*k-k*d)]
    z = [sum(f[a:a+p*d:d]) if a+k*d < n else 0 for a, d in omega]
    by_site = [sum(f[x] for x in (a, a+k*d)) for a, d in omega]
    require(all(v == 0 or v == y for v, y in zip(z, by_site)))
    values = [sum(v*(e[a+i*d]+e[a+(k-i)*d]) for v, (a, d) in zip(z, omega))
              for i in range(p)]
    require(values[0] >= 0)
    require(all(abs(x-y) <= 50*k**3 for x, y in zip(values, values[1:])))
    for j in range(1, p):
        for arr, bound in ((f, 12*k**3), (e, 24*k**4)):
            direct = sum(arr[a]*e[a+j*d]+arr[a+k*d]*e[a+(k-j)*d] for a, d in omega)
            row = sum(arr[x]*(sum(e[x+(i-x//k)*j] for i in range(k))-e[x])
                      for x in range(k*k))
            require(direct == row and abs(row) <= bound)
    # Use all cutoffs for the mixed columns, independently of the size condition.
    for T in (1, 2, k):
        R = {i for i in range(k) if T*(k-abs(G[i])) >= k}
        mixed = sum(abs(v) for v, (a, d) in zip(z, omega) if a % k in R)
        opposite = all_pairs = wrong = 0
        for b in range(p):
            cell = [f[x] for x in range(b, n, p) if x % k in R]
            opposite += cell.count(-1)*cell.count(1)
            complete = [f[x] for x in range(b, k*p, p) if x % k in R]
            require(len(complete) == len(R) and len(complete)-len(cell) <= 2)
            all_pairs += complete.count(-1)*complete.count(1)
            wrong += min(complete.count(-1), complete.count(1))
        require(len(R)*wrong <= 2*all_pairs <= 2*mixed+4*p*len(R))
        require(2*k*mixed <= T*values[0] and opposite <= mixed)
    return len(omega)


def last_constants(H):
    """Check all numerical relaxations at the lowest permitted scale."""
    k = H**100
    p, M, J = k+1, H**25, 1024*H**4
    m = k//H
    require(k == M**4 and 2*M*M <= k and J < p)
    E = Fraction(100*k**4, H**25)
    require(17*k**4+50*M**3*k**3 <= M*E)
    mass = Fraction(E*H**12, 2*k)
    D = Fraction(500*k*k, H**12)
    require(Fraction(k*k, 2*H**12)+k+4*p+2*mass/m <= D)
    require(Fraction(p*(k-5*H), 2*H) >= D+Fraction(k*p, 4*H))
    W = 2+2*D/m
    U = Fraction(10*p, m)+4*D/m+W
    C = Fraction(10*p*p, m)+4*p*D/m+p*W
    require(U*H**11 <= 10000*k and C*H**11 <= 10000*k*k)
    require((4*mass+8*k*D+(6+2*U)*k*k)*H**11 <= 100000*k**3)
    margin = Fraction(1, 128)-Fraction(4, 1024)-Fraction(10000, H**7)-Fraction(409600000, H**3)
    require(margin > 0)
    return margin


def main():
    rng = Random(176)
    samples = windows_checked = 0
    for p in (4, 6, 8, 10, 12):
        # The identities are unchanged under a global sign flip.
        for tail in product((-1, 1), repeat=p-1):
            moments((1, *tail))
            samples += 1
    print(samples, "cyclic words up to global sign")
    print(sum(partitions(k) for k in range(5, 16, 2)), "partitions with a marked initial interval")
    for k in range(7, 42, 2):
        for _ in range(16):
            p = k+1
            R = {0, 1, 2} | {i for i in range(k) if rng.randrange(2)}
            f = [rng.choice((-1, 1)) for _ in range(k*p)]
            w = [rng.choice((-1, 1)) for _ in range(p)]
            sigma = [rng.choice((-1, 1)) for _ in range(k)]
            windows_checked += windows(f, k, R, sigma, w)
    print(windows_checked, "local comparisons on arbitrary strings")
    count = 0
    for k in (5, 7, 11, 13, 17, 19, 23, 29, 31):
        f = [(-1)**(x//k) if x % k == 0 else (1 if x % k <= k//2 else -1)
             for x in range(k*(k-1)+1)]
        count += square(k, f, 1, rng)
    for k in (7, 15, 31):
        f = [(-1)**(x//((k+1)//2)) for x in range(k*k-1)]
        count += square(k, f, k-1, rng)
    print(count, "progressions in the extended squares of avoiding examples")
    print("minimum margin at H = 10000:", last_constants(10000))


if __name__ == "__main__":
    main()
