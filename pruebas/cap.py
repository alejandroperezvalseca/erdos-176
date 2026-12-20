"""Independent exact checks for notes/cap.md. Only the standard library is needed."""

from itertools import product

from large import require


def prices():
    for p in range(8, 1026, 2):
        for m in range(p//2+1):
            require((3*p-8)*min(4*m, p) <= 16*m*(p-2-m), p, m)
    for p in range(8, 66, 2):
        for a, b in product(range(p//2+1), repeat=2):
            for d in range(p+1):
                fee = max(0, 2*d-4*(a+b))
                require(min(2*d, p) <= min(4*a, p)+min(4*b, p)+fee, p, a, b, d)


def tests(p):
    """Allow every transversal, even those unattainable by a choice of w."""
    h = p//2
    for bits in product(range(2), repeat=h):
        first = tuple(i+bit*h for i, bit in enumerate(bits))
        later = tuple((d+h) % p for d in first if (2*d) % p in first)
        yield first, later


def check(p):
    h = p//2
    high = low = 0
    rules = list(tests(p)) if h % 2 else []
    # Remove global sign symmetry, then identify duplicate cyclic change vectors.
    seen = set()
    for g in range(1 << (p-1)):
        mask = (1 << p)-1
        delta = tuple((g ^ (((g << d) | (g >> (p-d))) & mask)).bit_count()
                      for d in range(p))
        if delta in seen:
            continue
        seen.add(delta)
        total = sum(delta)
        cap = tuple(min(2*x, p) for x in delta)
        if h % 2 == 0:
            worst = sum(map(min, cap[:h], cap[h:]))
            require(total <= 2*worst, p, g)
            high += 1
            continue
        even = sum(delta[::2])
        for initial, later in rules:
            volume = sum(cap[d] for d in initial)
            require(even <= volume, p, g, initial)
            if 3*volume >= total:
                high += 1
                continue
            low += 1
            a = sum(d % 2 for d in initial)
            require(6*a <= p, p, g, initial)
            i = sum(delta[d] for d in initial)
            j = sum(delta[d] for d in later)
            require(8*total-p*p <= 6*(2*i+j), p, g, initial)
    return high, low


def constants():
    cases = (
        (32, 48, 5597, lambda k: (3*k-5)*(k*k-152*k-9),
         lambda k: 3*((48*k-268656)*k*k+23456*k+1440)),
        (33, 48, 5769, lambda k: (3*k-5)*(k*k-240*k-25),
         lambda k: 3*((51*k-294213)*k*k+37125*k+4125)),
        (32, 16, 5542, lambda k: (k-1)*(k*k-125*k-18)-32*(k+1),
         lambda k: (48*k-266000)*k*k+7200*k-1344),
    )
    for length, multiple, threshold, lower, expanded in cases:
        for k in (3, 10, threshold-1, threshold, 5769, 12348, 10**8):
            upper = k*k*(16*length*(length-1)+3*(k-1))
            require(3*length*lower(k)-multiple*upper == expanded(k), k)
            require((expanded(k) > 0) == (k >= threshold), k)


if __name__ == "__main__":
    prices()
    constants()
    counts = [check(p) for p in range(2, 17, 2)]
    print("Cyclic checks, high and low branches", *map(sum, zip(*counts)))
    print("All truncation and polynomial checks passed.")
