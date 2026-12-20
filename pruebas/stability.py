"""Exact indexing and algebra checks for notes/stability.md. Standard library only."""

from collections import Counter
from itertools import product
from math import isqrt
from random import Random


def require(condition, *message):
    if not condition:
        raise ArithmeticError(message)


def windows(k):
    return [tuple(range(a, a + (k + 1) * d, d))
            for d in range(1, k) for a in range(k * (k - d))]


def indices(k):
    """Check the identities on formal monomials, including the two boundaries."""
    n = k * k
    q = k - 1
    w = windows(k)
    require(2 * len(w) == n * q, k)
    for j in range(1, k + 1):
        left = Counter((row[0], row[j]) for row in w)
        left.update((row[k], row[k-j]) for row in w)
        right = Counter((x, x+(i-x//k)*j) for x in range(n)
                        for i in range(k) if i != x//k)
        require(left == right, k, j)
        require(all(0 <= y < n for _, y in right), k, j)
    for i in range(k):
        # Difference between the two shifted ranges of starts, before reversal.
        left = Counter((row[1], row[i+1]) for row in w)
        left.subtract((row[0], row[i]) for row in w)
        right = Counter()
        for d in range(1, k):
            for a in range(d):
                b = n - k*d + a
                right[b, b+i*d] += 1
                right[a, a+i*d] -= 1
                require(b + q*d < n, k, d, b)
        require(left == right, k, i)
    for d in range(1, k):
        for a in range(n-(k+1)*d):
            require(a+d < n-k*d, k, d, a)
    p = k + 1
    for r in range(3, p+1, 2):
        if p % r:
            continue
        s = p//r
        for u in range(s):
            flat = sorted(u+b*s+c*p for b in range(r) for c in range(q))
            require(flat == list(range(u, u+r*q*s, s)), k, u)
            require(flat[-1] < n, k, u)
    for a in range(p//2):
        h = p//2
        u = list(range(a, a+k*p, p))
        v = list(range(a+h, a+h+q*p, p))
        require(sorted(u+v) == list(range(a, a+(2*k-1)*h, h)), k, a)
        require(u[-1] == n+a-1 and max(u[-2], v[-1]) < n, k, a)


def check_word(k, f):
    """Test every step in the energy estimate on an avoiding prefix."""
    n = k*k
    q = k-1
    p = k+1
    for d in range(1, k+1):
        for a in range(n-q*d):
            require(abs(sum(f[a:a+k*d:d])) == 1, k, a, d)
    x = [[f[t] for t in row] for row in windows(k)]
    z = [sum(row) for row in x]
    b = sum(u*u for u in z)
    m = len(x)
    t = [[sum(row[i]*row[j]+row[k-i]*row[k-j] for row in x)
          for j in range(p)] for i in range(p)]
    c = [sum(y*(row[i]+row[k-i]) for row, y in zip(x, z)) for i in range(p)]
    require(c[0] == b == c[k], k)
    for i in range(k):
        require(-2*n <= t[0][i+1] <= 0, k, i)
        for j in range(i+1, p):
            require(t[i][j] <= 2*i*k*q, k, i, j)
        delta = c[i+1]-c[i]-t[0][i+1]+t[0][k-i]
        require(abs(delta) <= 2*k*q, k, i, delta)
        require(c[i] >= b-4*n*i, k, i)
    for ell in range(1, p//2+1):
        v = [sum(row[:ell])+sum(row[-ell:]) for row in x]
        norm = sum(w*w for w in v)
        require(norm == sum(t[i][j]+t[i][k-j] for i in range(ell)
                            for j in range(ell)), k, ell)
        require(3*norm <= 6*ell*m+4*n*ell*ell*(ell-1), k, ell)
        require(3*ell*b <= n*(16*ell*(ell-1)+3*q), k, ell)
    require(9*b*b <= 196*n*n*k, k)
    gaps = sum(f[a] != f[a+d*p] for d in range(1, k) for a in range(n-d*p))
    errors = sum(min(f[i::p].count(1), f[i::p].count(-1)) for i in range(p))
    require(q*errors <= 2*gaps <= b, k)


def examples():
    total = 0
    k = 3
    for f in product((-1, 1), repeat=9):
        if all(abs(sum(f[a:a+k*d:d])) == 1
               for d in range(1, k+1) for a in range(9-2*d)):
            check_word(k, f)
            total += 1
    random = Random(176)
    for k in (7, 15, 31):
        h = (k+1)//2
        halves = (product((-1, 1), repeat=h) if k == 7 else
                  [tuple(random.choice((-1, 1)) for _ in range(h)) for _ in range(3)])
        for half in halves:
            block = half + tuple(-v for v in half)
            check_word(k, (block*k)[:k*k])
            total += 1
    return total


def constants():
    for k in range(3, 1000001, 2):
        ell = isqrt((k-1)//4)+1
        require(4*(ell-1)**2 < k <= 4*ell**2 and 2*ell <= k+1, k)
        t = isqrt(25*k)
        if t < k//2:
            require(k > 100 and 15*((k-1)**2-10) >= 14*k*k, k)
        if k >= 900:
            # At r <= sqrt(k)/10, compare the square-root coefficients.
            require((k*k-1)*(5*900-5-30)*3 > 14*900*k*k, k)


if __name__ == "__main__":
    for length in range(3, 30, 2):
        indices(length)
    print("Index identities passed for odd lengths through 29.")
    print("Checked the energy estimates on", examples(), "prefixes.")
    constants()
    print("Integer parameter checks passed through 1,000,000.")
