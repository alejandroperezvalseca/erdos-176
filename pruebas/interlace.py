"""Independent arithmetic for the two interlaced grids in notes/interlace.md."""

from fractions import Fraction as R

from large import require
from projection import check, coverage as previous
from square_audit import original


def price(k, j, case):
    p, t, a = k+1, max(3, j+1), 2*j+2
    if case == "shifted":
        return (p-2*a)*(3*p*p-20*(2*t+4)*p), 20
    require(case == "light")
    gamma = 2*(p-a)-R(p,2)-R(2*a*a,p)
    value = gamma*(R(p*p,9)-1-(2*t+3)*p)
    den = 18*p
    require((value*den).denominator == 1)
    return int(value*den), den


def coverage(k):
    return previous(k) or (k % 4 == 1 and k >= 242)


def main():
    for case in ("shifted", "light"):
        tests = tuple((k, *check(k, 11, 33, 2950, case, price)) for k in range(249, 293, 4))
        require(len(tests) == 11 and all(t[3] for t in tests))
        print(case, "lengths, breakpoints", len(tests), sum(t[2] for t in tests))
        print("Minimum excess and length", *min((x[1], x[0]) for x in tests))

    # Check all admissible differences at the worst endpoint for each sum.
    count = 0
    for p in range(250, 294, 4):
        for j in range(11):
            a = 2*j+2
            s = p-a
            gamma = 2*s-R(p,2)-R(2*a*a,p)
            for m in range(p+1):
                z = min(a, m, p-m)
                require(gamma*min(2*m,p) <= 2*m*(2*s-m)-2*z*z)
                count += 1
    print("Pair prices", count)
    cases = tuple(original())
    extra = tuple(k for k in cases if coverage(k) and not previous(k))
    require(extra == (253, 261, 273, 277))
    print("Additional lengths", *extra)


if __name__ == "__main__":
    main()
