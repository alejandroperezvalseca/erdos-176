"""Exact checks for the seven cutoffs in notes/odd.md."""

from itertools import product

from large import require


# divisor, cutoff, multiplier, number of slots, stability parameter
PARAMETERS = (
    (3, 292, 14, 23, 7),
    (5, 436, 13, 32, 9),
    (7, 591, 12, 36, 11),
    (11, 941, 11, 39, 13),
    (13, 1132, 11, 40, 15),
    (17, 1542, 11, 42, 17),
    (19, 1760, 11, 44, 18),
)


def certificate(r, k, a, length, t):
    require(r >= 3 and r % 2, r)
    require(k >= 150 and a > 0 and length > 0 and 12*(length-1) <= k, k)
    require(t >= 1 and 2*t <= k+1, t)
    total = 0
    for j in range(length):
        share = a*(33*k-90-280*j)-160*k
        require(share >= 0, k, j)
        s = k-1-2*j
        w = (33*k)//10-8-28*j
        require((8*(k+1)+w+16*j)**2 <= 128*(k+1)*s, k, j)
        total += share*(s*s-(2*r*(j+1))**2)
    gap = 3*t*total-20*r*a*a*k*k*(16*t*(t-1)+3*k)
    require(gap > 0, k, gap)
    return gap


def covered(k):
    return any(k >= cutoff and (k+1) % r == 0 for r, cutoff, *_ in PARAMETERS)


if __name__ == "__main__":
    for r in (3, 5, 7):
        for s in range(1, 4):
            for row in product(range(-s, s+1), repeat=r):
                require(sum(row)**2+sum(s*s-y*y for y in row) >= s*s, row)
    for params in PARAMETERS:
        print(*params, certificate(*params))
