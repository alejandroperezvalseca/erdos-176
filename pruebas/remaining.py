"""List the lengths left by the theorems and the recorded integer tests."""

from math import isqrt
from pathlib import Path


def remaining():
    recorded = Path(__file__).resolve().parents[1] / "resultados" / "goss.txt"
    rows = [tuple(map(int, row.split())) for row in recorded.read_text().splitlines()]
    if any((k != 2*i+3 or min(a, b) <= 0) for i, (k, a, b) in enumerate(rows)):
        raise ValueError("Invalid sequence of recorded pivots")
    for k in range(rows[-1][0]+2, 1940, 2):
        if not any((k+1) % r == 0 for r in range(3, isqrt(k//100)+1, 2)):
            yield k


if __name__ == "__main__":
    cases = list(remaining())
    print(len(cases), "odd lengths remaining")
    if cases:
        print(*cases)
