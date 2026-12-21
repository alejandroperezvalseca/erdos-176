"""Audit the analytic cases 193 and 201 in notes/bias.md."""

from fractions import Fraction as R
from itertools import product

from coupling import check, coverage as earlier
from large import require
from square_audit import original


def tight(k, j, case):
    p, t, a = k+1, max(3, j+1), 2*j+2
    s, r = p-a, p-2*a
    if case == "heavy":
        b, c = 2*t+4, 2*j+10
        require(4 <= 2*b-c <= 22)
        return r*(3*p*p-20*b*p+(4*(2*b-c)+10)*p), 20
    D = 2*s*s-a*a-(a+2)**2
    u = 5*p*p-6*p*a-9*a*a
    base = u*(p*p-8-9*(2*t+3)*p-4*p)+27*p*D
    if case == "diagonal":
        return base, 27*p
    require(case == "bias")
    return (r*s*base+9*u*(t-j)*p*r*r)//(27*p*r*s+9*u*(t-j)), 1


def direct(k, j):
    """Solve the two simultaneous lower bounds at their crossing."""
    p, t, a = k+1, max(3, j+1), 2*j+2
    s, r = p-a, p-2*a
    b, d = tight(k, j, "diagonal")
    c = 5*p*p-6*p*a-9*a*a
    A, B = R(b+9*c*(t-j)*p, d), R(18*c*(t-j), d)
    D, E = 2*r*s, p*a*r
    bias = (A+E)/(D+B)
    require(0 <= bias <= p//2)
    height = D*bias-E
    require(height == A-B*bias)
    require(tight(k, j, "bias") == (height.numerator//height.denominator, 1))


def cubic(p, j, g):
    t = max(3, j+1)
    amount, den = tight(p-1, j, "heavy")
    r = p-4*j-4
    for extra in (0, 1):
        b, c = 2*t+3+extra, 2*j+9+extra
        raw = g**3-p*g*g+p*p*g-4*g-2*p*(b*p+c*(2*g-p))
        require(2*(4*g-p)*amount <= den*r*raw)


def coverage(k):
    return earlier(k) or k >= 188


def main():
    for k in (193, 201):
        n = 0
        for g, j in product(range((k+1)//2, k+2), range(11)):
            cubic(k+1, j, g)
            n += 2
        print(k, "cubic comparisons", n)
        for j in range(9):
            direct(k, j)
        print(k, "heavy", check(k, 11, 32 if k == 193 else 33,
                                 2900 if k == 193 else 3000, "heavy", tight))
    print(201, "two light diagonals", check(201, 9, 36, 2900, "diagonal", tight))
    v = [0,266,241,215,189,161,128,78,0]
    print(193, "bias", check(193, 9, 0, 2810, "bias", tight, v))
    missing = tuple(k for k in original() if not coverage(k))
    print("Outside this analytic proof", *missing)
    require(missing == (163, 165, 171, 175, 177, 183, 187))


if __name__ == "__main__":
    main()
