"""Unified finite part of the proof of Goss's square bound.

The default follows the paper. With --alternative the eight column-score
calculations are replaced by eight more matrix checks. Both routes use
the recorded pivots unless --matrix is given the path to a compiled
goss.cpp or goss_avx.cpp executable. See notes/square.md.
"""

import argparse
from pathlib import Path
import subprocess

from large import require
from profile_bound import CASES, HEIGHT, LENGTH, gap, prices, upper
from reverse import projection
from twin import ceiling


def matrix_lengths(alternative):
    return list(range(3, 202, 2)) + [205] + (list(CASES) if alternative else [])


def matrix_check(k_values, executable=None):
    table = Path(__file__).resolve().parents[1] / "resultados" / "goss.txt"
    rows = [tuple(map(int, row.split())) for row in table.read_text().splitlines()]
    require(all(len(row) == 3 and min(row) > 0 for row in rows))
    require([row[0] for row in rows] == sorted(set(row[0] for row in rows)))
    required = [row for row in rows if row[0] in k_values]
    require([row[0] for row in required] == k_values)
    if executable is not None:
        for expected in required:
            res = subprocess.run([str(Path(executable).resolve()), str(expected[0])],
                                 check=True, stdout=subprocess.PIPE, text=True)
            actual = tuple(map(int, res.stdout.split()))
            require(actual == expected, expected, actual)
            print(*actual, flush=True)
    return len(required)


def strip(k, j):
    """Integer lower bound on W_j used in the shorter comparison."""
    p, s = k+1, k-1-2*j
    a = 2*j+2
    require(a <= p//4 and s >= p//2)
    result = 2*s*s-a*a-(a+2)**2
    for r in (3, 5, 7):
        if p % r == 0:
            result = max(result, (p//r)*(s*s-r*r*a*a))
    if p % 4 and p % 3 == 0:
        return result

    # For 0 < m <= p/4 the ratio V(m)/P(m) is nonincreasing.
    # Afterwards V is concave, and P is affine between the listed points.
    cuts = (p//4, p//2, s) if not p % 4 else (p//2, s)
    variants = []
    for target, price in prices(k, j):
        variants.append(min(ceiling(max(0, target)*(2*m*(2*s-m)-2*a*a), price(m))
                            for m in cuts))
    return max(result, min(variants))


def short_check(k):
    """Keep subdividing until each interval has a strictly positive margin."""
    p, q = k+1, k-1
    require(203 <= k < 1940 and k % 2)
    bounds = [strip(k, j) for j in range(LENGTH+1)]
    losses = [8*p*j*(q-2*j) for j in range(LENGTH+1)]
    coeff, fee, den = projection(k, LENGTH, HEIGHT)
    require(min(coeff) >= 0)
    todo = [(bounds[0], p*q*q)]
    intervals = 0
    margin = None
    while todo:
        lo, hi = todo.pop()
        require(0 <= lo <= hi <= p*q*q)
        score = sum(c*max(b, lo-d) for c, b, d in zip(coeff, bounds, losses))
        excess = score-fee-den*upper(k, lo, hi)
        if excess > 0:
            margin = excess if margin is None else min(excess, margin)
            intervals += 1
        elif lo < hi:
            mid = (lo+hi)//2
            todo.extend(((lo, mid), (mid+1, hi)))
        else:
            return 0, excess
    return intervals, margin


def finite(k_values):
    """Recompute every comparison outside the selected matrix cases."""
    coarse, fine, total = [], [], 0
    for k in range(203, 1940, 2):
        if k in k_values:
            continue
        if k in CASES:
            result = gap(k)
            require(result > 0, k, result)
            fine.append(k)
            print("Column scores", k, result, flush=True)
        else:
            count, result = short_check(k)
            require(count and result > 0, k, count, result)
            coarse.append(k)
            total += count
    require(tuple(fine) == tuple(k for k in CASES if k not in k_values))
    require(sorted(k_values+coarse+fine) == list(range(3, 1940, 2)))
    print("Short comparison", len(coarse), "lengths,", total, "intervals")
    print("Full column scores", len(fine), "lengths")
    return len(coarse)+len(fine)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--alternative", action="store_true",
                        help="replace all eight column scores with matrix checks")
    parser.add_argument("--matrix", type=Path, help="run an exact matrix executable")
    args = parser.parse_args()
    lengths = matrix_lengths(args.alternative)
    small = matrix_check(lengths, args.matrix)
    print("Matrix checks", small, "recomputed" if args.matrix else "read from the table")
    count = finite(lengths)
    require(small+count == 969)
    print("All 969 odd lengths from 3 to 1939 accounted for")
