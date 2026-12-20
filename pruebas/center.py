"""Independent integer checks for notes/center.md, using only the standard library."""

from itertools import product
from random import Random

from large import require


def strips(f):
    k = int(len(f) ** 0.5)
    n, p, q = k*k, k+1, k-1
    require(len(f) == n, k)
    # Construct the directed domain by reflecting positive progressions.
    omega = {}
    for d in range(1, k):
        for a in range(n-k*d):
            z = sum(f[a:a+k*d+1:d])
            omega[a, d] = omega[a+k*d, -d] = z
    require(len(omega) == q*n, k)
    # Many of the changes of variables are valid even on unbalanced words.
    earlier = {}
    weights = []
    for j in range(q//2):
        s = q-2*j
        start, stop = p*j, p*(q-j)
        col = [sum(f[start+b:stop:p]) for b in range(p)]
        weight = p*s*s-sum(v*v for v in col)
        require(not weights or weights[-1]-weight <= 8*k*k, k, j)
        weights.append(weight)
        test = {}
        direct = {(a, d) for a, d in omega if start <= a+j*d < stop
                  and 0 <= a+(j+k)*d < n}
        for x in range(start, stop):
            c = x//k
            g = s*f[x]-col[x % p]
            for d in range(-c, k-c):
                if d:
                    test[x-j*d, d] = g
        require(test.keys() == direct, k, j)
        require(sum(t*t for t in test.values()) == q*s*weight, k, j)
        for i, (values, old) in earlier.items():
            require(test.keys() <= values.keys(), k, i, j)
            r = j-i
            # The full cyclic sum and the term for 0 disappear.
            tail = sum(g*old[((a+j*d)-r*(k-(a+j*d)//k)) % p]
                       for (a, d), g in test.items() if d == 1 or d == -q)
            exact = sum(g*old[(a+i*d) % p] for (a, d), g in test.items())
            require(exact == -tail, k, i, j, exact, tail)
            require(abs(tail) <= (q-2*i)*weight, k, i, j)
        earlier[j] = test, col
    return len(omega)


def one_column():
    # For every possible ordered pair of column populations, verify the
    # extremal value behind the estimate in Section 3, with integer arithmetic.
    count = 0
    for s in range(2, 128, 2):
        for t in range(0, s+1, 2):
            for j in range(22):
                p = s+2*j+2
                lower = (s-t)*(s*s-t*t)+2*t*(s-t)*(s-p+t)
                require(lower == (s-t)*((s+t)**2-2*p*t), s, t, j)
                require(((s+t)**2-2*p*t+2*p*(s+t))**2 >=
                        8*p*s*(s+t)**2, s, t, j)
                count += 1
    return count


def comparison(k):
    for j in range(22):
        require((8*(k+1)+3*k+16*j)**2 <= 128*(k+1)*(k-1-2*j), k, j)
    gap = 9*57*(22*(k-242)-64*sum(range(22)))-1024*(5472+3*(k-1))
    require(gap == 8214*k-15915660 > 0, k, gap)


if __name__ == "__main__":
    rng = Random(176)
    total = sum(strips(f) for f in product((-1, 1), repeat=9))
    for k in range(5, 28, 2):
        for _ in range(3):
            total += strips(rng.choices((-1, 1), k=k*k))
    for k in range(1940, 10001):
        comparison(k)
    print(total, "directed windows,", one_column(), "column estimates, comparisons through 10000")
