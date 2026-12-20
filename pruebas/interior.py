"""Checks for the masked grid and the projection in notes/interior.md.

The Lean proofs apply at all lengths. These checks use small exhaustive
instances of the local rules and recover each final quadratic by differences.
"""

from itertools import product

from large import require


def fringe(p):
    """Treat the missing vertex of each cycle separately."""
    k = p-1
    count = 0
    for j in range((k-1)//2+1):
        a = j+3
        if a > k:
            continue
        kept = set(range(a, k-a))
        for i, v in product(kept, repeat=2):
            for x in (p*i+(i-v), p*v+2*(i-v)):
                require(p*j <= x < (k-1-j)*p)
        for bits in product((0, 1), repeat=k):
            for d in range(p):
                # By complementing the word it is enough to select 1 at i.
                lost = []
                for i in range(k):
                    v = (i-d) % p
                    if v < k and bits[i] and not bits[v] and (i not in kept or v not in kept):
                        lost.append(i if i not in kept else v)
                require(len(set(lost)) == len(lost) <= 2*a, p, j, bits, d)
                count += 1
    return count


def prices():
    """Enumerate both error counts, including the saturation points."""
    count = 0
    for p in range(8, 131, 2):
        for a in range(2, p//4+1, 2):
            s = p-a
            for m in range(p//2+1):
                for n in range(max(0, m-a), min(m+a, p//2)+1):
                    x, y = min(4*m, p), min(4*n, p)
                    require((p-2*a)*(2*x+y) <= 8*(m*(s-m)+n*(s-n)), p, a, m, n)
                    count += 1
    return count


def coefficients(f, K):
    # f(K+t) = A t^2 + B t + C
    C, f1, f2 = (f(K+t) for t in range(3))
    A, rem = divmod(f2-2*f1+C, 2)
    B = f1-C-A
    require(not rem and A >= 0 and B >= 0 and C > 0)
    require(f(K+10**4) == A*10**8+B*10**4+C)
    return A, B, C


def projection(K, a, b, d, z, M, L, r=1):
    require(4*(2*(M-1)+2) <= K+1 and 2*L <= K+1)
    for j in range(M):
        require(9*K+6*z-168*j >= 0)
        coefficients(lambda k: 128*(k+1)*(k-1-2*j)-(11*k+8+z-12*j)**2, K)

    def difference(k):
        lower = sum((9*k+6*z-168*j)*(r*k-a-b*j) for j in range(M))
        return 3*L*lower-128*d*k*(16*L*(L-1)+3*(k-1))

    return coefficients(difference, K)


if __name__ == "__main__":
    print("Selected boundary counts", sum(fringe(p) for p in (6, 8, 10, 12)))
    print("Paired column prices", prices())
    for row in ((894, 99, 20, 8, 272, 40, 13),
                (1389, 147, 28, 12, 427, 45, 16),
                (1208, 128, 36, 8, 370, 31, 15)):
        print("Threshold and quadratic coefficients", row[0], *projection(*row))
