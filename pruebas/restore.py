"""Check the stronger correlation and exact heights in notes/restore.md."""

from math import isqrt

from interlace import price as diagonal
from large import require
from projection import check, floor
from quartets import coverage as earlier, price as quartets
from square_audit import original


def gain(k, j, v, B):
    p, q = k+1, k-1
    s = q-2*j
    target = 128*(p*q-4*j*k)
    u = isqrt(target)
    trial = 11*k
    for _ in range(3):
        trial = (trial+target//trial)//2
    require(trial-(trial*trial > target) == u)
    w = u-8*p
    norm = (k+4*j)*s*v[j]
    norm += 4*sum((i+1)*(q-2*i)*v[i] for i in range(1, j))
    norm += 4*j*sum((q-2*i)*v[i] for i in range(j+1, len(v)))
    cost = (v[j]*norm+k-1)//k
    edge = max(k-(j+1)**2, 0)
    penalty = 16*B*v[j]*s*(edge*(edge+1)//(j+1))
    value = B*v[j]*(3*w-88)-12*cost
    require(value >= 0)
    return value, penalty


def check_steps(k, M):
    """Sweep every possible site y, one interval per nonzero step."""
    p, q, n = k+1, k-1, k*k
    count = 0
    for j in range(1, M):
        for i in range(1, j+1):
            changes = {}
            for d in range(-q, k):
                if not d:
                    continue
                shift = (k-i-j)*d
                low = max(0, p*j-shift, -(k-i)*d)
                high = min(n, p*(q-j)-shift, n-(k-i)*d)
                if d > 0:
                    low = max(low, n-k*d)
                else:
                    high = min(high, -k*d)
                if low < high:
                    changes[low] = changes.get(low, 0)+1
                    changes[high] = changes.get(high, 0)-1
            active = 0
            for y in sorted(changes):
                active += changes[y]
                require(0 <= active <= i)
            require(active == 0)
            count += 1
    return count


def coverage(k):
    return (earlier(k) or k >= 226 or (k >= 164 and (k+1) % 5 == 0)
            or (k >= 195 and (k+1) % 7 == 0))


TESTS = (
    (164, 10, 32, 2450, 5, floor),
    (169, 10, 32, 2450, 5, floor),
    (174, 10, 32, 2450, 5, floor),
    (195, 10, 35, 2700, 7, floor),
    (202, 10, 35, 2700, 7, floor),
    (231, 11, 35, 2800, None, quartets),
    (235, 11, 35, 2800, None, quartets),
    (241, 11, 35, 2900, "shifted", diagonal),
    (241, 11, 35, 2900, "light", diagonal),
)


def main():
    for k, M, t, C, case, price in TESTS:
        excess, points, tight = check(k, M, t, C, case, price, gain)
        require(tight)
        print(k, case, excess, points)
    print("Pairs of slots", sum(check_steps(k, M) for k, M in sorted({s[:2] for s in TESTS})))
    candidates = tuple(original())
    extra = tuple(k for k in candidates if coverage(k) and not earlier(k))
    print("New lengths", *extra)
    missing = tuple(k for k in candidates if not coverage(k))
    print("Outside the analytic proof", *missing)
    require((len(missing), len(candidates)) == (17, 1724))


if __name__ == "__main__":
    main()
