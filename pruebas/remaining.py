"""List the lengths left by the theorems and the recorded integer tests."""

from math import isqrt
from pathlib import Path

from odd import covered
from twin import gap
from kernel import gap as kernel_gap
from reverse import gap as reverse_gap
from quarter import gap as quarter_gap
from edges import CASES, gap as edge_gap
from profile_bound import CASES as LAST, gap as profile_gap


def remaining():
    recorded = Path(__file__).resolve().parents[1] / "resultados" / "goss.txt"
    rows = [tuple(map(int, row.split())) for row in recorded.read_text().splitlines()]
    checked = {k for k, _, _ in rows}
    if sorted(checked) != [k for k, _, _ in rows] or any(
            k < 3 or k % 2 == 0 or min(a, b) <= 0 for k, a, b in rows):
        raise ValueError("Invalid sequence of recorded pivots")
    for k in range(3, 1940, 2):
        if k in checked or covered(k) or (k >= 31 and gap(k) > 0):
            continue
        if 191 <= k < 818 and kernel_gap(k) > 0:
            continue
        if 191 <= k < 386 and reverse_gap(k) > 0:
            continue
        if k in (243, 247) and quarter_gap(k) > 0:
            continue
        if k in CASES and edge_gap(k) > 0:
            continue
        if k in LAST and profile_gap(k) > 0:
            continue
        if not any((k+1) % r == 0 for r in range(3, isqrt(k//100)+1, 2)):
            yield k


if __name__ == "__main__":
    cases = list(remaining())
    print(len(cases), "odd lengths remaining")
    if cases:
        print(*cases)
