"""Column averages for missing reverse incidences. See notes/edges.md."""

from functools import lru_cache
from itertools import accumulate

from large import require
from quarter import compare, strip_bound
from reverse import strip
from twin import ceiling


def charge(k, i, j):
    """For each step add the two complementary sets by intervals."""
    p, q, n = k+1, k-1, k*k
    require(1 <= i <= j and 4*(j+1) <= p)
    first = [0]*(n+1)
    second = [0]*(n+1)
    def add(vector, start, end):
        if start < end:
            require(0 <= start < end <= n)
            vector[start] += 1
            vector[end] -= 1
    for d in range(-q, q+1):
        if not d:
            continue
        offset = (k-i-j)*d
        start = max(p*j, -k*d)
        end = min(p*(q-j), n-k*d)
        if start >= end:
            continue
        # A_j contains x. Count incidences with y = x + offset outside A_i.
        add(first, start, min(end, p*i-offset))
        add(first, max(start, p*(q-i)-offset), end)
        # Now index by y in A_i. The second test also requires y-kd in [0,n).
        bot = max(start+offset, p*i)
        top = min(end+offset, p*(q-i))
        add(second, bot, min(top, k*d))
        add(second, max(bot, n+k*d), top)

    def peak(vector, slot, other):
        data = list(accumulate(vector))
        s = q-2*slot
        score = 0
        for b in range(p):
            column = data[p*slot+b:p*(q-slot):p]
            require(len(column) == s)
            score = max(score, s*max(column)+sum(column))
        return ceiling(score*(q-2*other), s)

    return peak(first, j, i), peak(second, i, j)


def charges(k, m):
    return {(i, j): charge(k, i, j) for j in range(1, m+1) for i in range(1, j+1)}


CASES = (231, 235, 241)


@lru_cache(maxsize=None)
def gap(k):
    require(k in CASES)
    bounds = [(strip_bound if k % 4 == 3 else strip)(k, j) for j in range(12)]
    return compare(k, bounds, 36, charges=charges(k, 11))


if __name__ == "__main__":
    for k in CASES:
        g = gap(k)
        require(g > 0, k, g)
        print(k, g)
