"""Check the four-shift price and the exact projections in notes/quartets.md."""

from fractions import Fraction as R

from interlace import coverage as earlier
from large import require
from projection import check
from square_audit import original


def amount_due(p, m):
    return 12*m + 4*min(2*m,p) + 4*min(4*m,p)


def least_price(p, j):
    """Minimize over every possible total, independently of the formula."""
    a = 2*j+2
    s = p-a
    best, site = min(
        (R(2*m*(2*s-m)-2*min(m,a,p-m)**2, amount_due(p,m)), m)
        for m in range(1, p+1)
    )
    rate = min(36*p*(p-2*a), 5*(7*p*p-8*p*a-16*a*a))
    require(best == R(rate,360*p))
    require(site in (p//4, p))
    return best


def price(k, j, _):
    p, t = k+1, max(3, j+1)
    demand = 3*R(p*p-4,2)-12*(t+j+3)*p
    value = least_price(p,j)*demand
    den = 720*p
    require((value*den).denominator == 1)
    return int(value*den), den


def coverage(k):
    return earlier(k) or k >= 242


def main():
    tests = tuple((k, *check(k, 11, 32, 2800, None, price)) for k in range(243, 268, 4))
    require(all(t[3] for t in tests))
    print("Lengths, breakpoints, positive pair counts",
          len(tests), sum(x[2] for x in tests), sum(11*(x[0]+1) for x in tests))
    print("Minimum excess and length", *min((x[1], x[0]) for x in tests))
    cases = tuple(original())
    extra = tuple(k for k in cases if coverage(k) and not earlier(k))
    require(extra == (243, 247, 255, 267))
    print("Additional lengths", *extra)
    missing = tuple(k for k in cases if not coverage(k))
    require((len(missing), len(cases)) == (22, 1724))
    print("Outside the analytic proof", *missing)


if __name__ == "__main__":
    main()
