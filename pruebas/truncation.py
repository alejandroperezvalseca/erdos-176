"""Verify the double truncation in notes/truncation.md."""

from fractions import Fraction as R

from interlace import price as diagonal
from large import require
from projection import check
from restore import coverage as earlier, gain
from square_audit import original


def price(k, j, case):
    p, t, a = k+1, max(3, j+1), 2*j+2
    if case == "shifted":
        return diagonal(k, j, case)
    if case == "main":
        return (p-2*a)*(3*p*p-20*(2*t+3)*p), 20
    require(case == "light")
    rate = 5*p*p-6*p*a-9*a*a
    return rate*(p*p-8-9*(2*t+3)*p), 27*p


def check_words(p):
    """Choose the worst shift from every opposite pair, independently."""
    h, mask = p//2, (1 << p)-1
    require(h % 2 == 1)
    count = 0
    for word in range(1 << (p-1)):
        if abs(2*word.bit_count()-p) > 2:
            continue
        alternate = word ^ (mask//3)
        if 2*abs(2*alternate.bit_count()-p) > p:
            continue

        def weight(d):
            rotated = ((word << d) & mask) | (word >> (p-d))
            delta = (rotated ^ word).bit_count()
            return 6*min(2*delta, p)+min(6*delta, 2*p)

        total = sum(min(weight(d), weight(d+h)) for d in range(h))
        require(total >= 2*p*p-16)
        count += 1
    return count


def coverage(k):
    return earlier(k) or k >= 218


def main():
    for case, M, t, C in (("main", 11, 34, 2800), ("shifted", 11, 34, 2800),
                           ("light", 10, 36, 2750)):
        excess, points, tight = check(225, M, t, C, case, price, gain)
        require(tight)
        print(case, excess, points)
    p = 226
    count = 0
    for j in range(10):
        a = 2*j+2
        q = R(5*p*p-6*p*a-9*a*a, 27*p)
        for m in range(1, p+1):
            bound = 2*m*(2*(p-a)-m)-2*min(m, a)**2
            fee = 6*min(2*m, p)+min(6*m, 2*p)
            require(q*fee <= bound)
            count += 1
    print("Pair totals", count)
    print("Cyclic words up to global sign", sum(check_words(p) for p in (6, 10, 14, 18)))
    candidates = tuple(original())
    extra = tuple(k for k in candidates if coverage(k) and not earlier(k))
    print("New lengths", *extra)
    missing = tuple(k for k in candidates if not coverage(k))
    print("Outside the analytic proof", *missing)
    require((len(missing), len(candidates)) == (16, 1724))


if __name__ == "__main__":
    main()
