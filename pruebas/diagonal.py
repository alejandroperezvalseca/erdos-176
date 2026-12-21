"""Check the masked second test in notes/diagonal.md by rational minimization."""

from large import require
from projection import check


def tilted(k, j, _):
    p, t = k+1, max(j+1, 3)
    return (p-4*(j+1))*p*(3*p-20*(2*t+3)), 20


def main():
    tests = tuple((k, *check(k, 11, 33, 2950, "tilted", tilted))
                  for k in range(237, 293, 4))
    require(len(tests) == 14 and all(sharp for _, _, _, sharp in tests))
    print("Lengths, breakpoints", len(tests), sum(x[2] for x in tests))
    print("Minimum excess and length", *min((x[1], x[0]) for x in tests))


if __name__ == "__main__":
    main()
