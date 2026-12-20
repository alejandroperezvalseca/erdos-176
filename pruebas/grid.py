"""Independent finite tests for notes/grid.md. Run from the repository root."""

from itertools import product
from random import Random

from large import require


def corners():
    # a, b are the two diagonal signs. y, z are their two crossed entries.
    tested = 0
    for a, b, y, z, r in product((-1, 1), repeat=5):
        if abs(r+a-y) != 1 or abs(r+b-z) != 1:
            continue
        penalty = (a-b)*(y-z)
        require(penalty in (0, 4), a, b, y, z, r)
        if a != b and penalty == 0:
            require(r+a-y == a, a, b, y, z, r)
        tested += 1
    return tested


def local():
    # With S2 fixed to +1, step the window forward three times.
    tested = 0
    for x2, x3, x4, v1, v2, v3 in product((-1, 1), repeat=6):
        s3 = 1+v1-x2
        s4 = s3+v2-x3
        s5 = s4+v3-x4
        if max(abs(s3), abs(s4), abs(s5)) > 1:
            continue
        require(v1 == -1 or x2 == 1)
        for w3 in (-1, 1):
            t3 = v3 if w3 == 1 else x3
            require(v1 != 1 or v2 != 1 or t3 != w3 or x4 != -1)
            tested += 1
    return tested


def rotations(p):
    """Check all columns up to global reversal and all independent quarter choices."""
    u = p//4
    tested = 0
    for rest in product((-1, 1), repeat=p-1):
        g = (1,)+rest
        delta = [sum(g[i] != g[i-d] for i in range(p)) for d in range(p)]
        for d in range(u):
            a, b, c, e = (delta[d+t*u] for t in range(4))
            require(abs(a-c)+abs(b-e) <= p, p, g, d)
        maximal = sum(max(delta[d], delta[d+p//2]) for d in range(p//2))
        require(8*maximal <= 3*p*p, p, g)
        tested += 1
    return tested


def check_roles(w):
    p = len(w)
    h = p//2
    q = p-2
    bad = {d for d in range(p) if w[d] != w[2*d % p]}
    late = {d for d in range(p) if d not in bad and 2*d % p in bad}
    require(len(bad) == h)
    for group, roles in ((bad, (1, 2)), (late, (1, 2, 3, 4))):
        if group is late and (p % 3 == 0 or h % 2 == 0):
            continue
        for t in roles:
            image = {d*t % p for d in group}
            require(len(image) == len(group), p, w, group, t)
            if t == 1 or h % 2:
                require(all((d+h) % p not in image for d in image), p, w, group, t)
            hits = set()
            for i in range(3, q-2):
                for j in range(q+1):
                    d = i-j
                    if i == j or d % p not in group:
                        continue
                    outer = (t == 1 or (t == 2 and group is late) or
                             (t == 3 and w[d] == w[3*d % p]))
                    x = (p*i if outer else p*j)+t*d
                    require(0 <= x < p*q and x % p in image and x not in hits, p, i, j, t)
                    hits.add(x)


def roles():
    rng = Random(176)
    for p in (10, 12, 14, 16, 18, 20, 32, 38, 64, 82, 128, 202, 256):
        h = p//2
        words = (product((-1, 1), repeat=h) if h <= 10 else
                 (tuple(rng.choices((-1, 1), k=h)) for _ in range(8)))
        for half in words:
            check_roles(half+tuple(-x for x in half))


def constants():
    for a, b, c, linear, extra, threshold in ((24, 158, 15, 570, -198, 12349),
                                               (20, 168, 25, 618, -90, 8657)):
        length = 2*a
        for k in (3, 100, threshold-1, threshold, 57284, 1000000):
            diff = (6*(k-1)*(k*k-b*k-c)-6*length*(k+1)
                    -k*k*(16*length*(length-1)+3*(k-1)))
            require(diff == 3*(k-threshold)*k*k+linear*k+extra)
            require((diff > 0) == (k >= threshold))


if __name__ == "__main__":
    constants()
    print("Corners checked", corners())
    print("Local comparisons checked", local())
    print("Quarter rotations checked", sum(rotations(p) for p in (4, 8, 12, 16)))
    roles()
    print("All role checks passed.")
