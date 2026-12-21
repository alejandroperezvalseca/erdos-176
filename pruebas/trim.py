"""Direct checks of the shorter strip losses in notes/trim.md."""

from itertools import product

from large import require
from residual import CASES as PREVIOUS, coverage as earlier
from square_audit import original


# K, L, M, denominator, difference between the two integer expressions.
CASES = (
    (435, 10, 25, 8, 223217065843200),
    (487, 10, 25, 9, 551624260352088),
    (473, 11, 19, 60, 2078842486421184),
)


def lost_pairs():
    tests = 0
    for p in range(4, 15, 2):
        for word in product((-1, 1), repeat=p):
            for d in range(p):
                for sign in (-1, 1):
                    lost = sum(word[i] == sign and word[(i-d) % p] == -sign
                               for i in {p-1, (p-1+d) % p})
                    require(lost <= 1)
                    tests += 1
    return tests


def sites():
    tests = 0
    for k in range(7, 86, 2):
        p = k+1
        for j in range(p//8):
            inside = range(max(3, j+1), k-max(3, j+1))
            for i, v in product(inside, repeat=2):
                for x in (p*i+(i-v), p*v+2*(i-v)):
                    require(j*p <= x < (k-1-j)*p)
                    tests += 1
    return tests


def pairs():
    tests = 0
    for p in range(8, 121, 2):
        for a in range(2, p//4+1, 2):
            s = p-a
            for x, y in product(range(p//2+1), repeat=2):
                if x <= y+a:
                    require((p-2*a)*x <= x*(s-x)+y*(s-y))
                    tests += 1
    return tests


def elimination():
    tests = 0
    for p in range(26, 510, 2):
        for g in range(p//2, p+1):
            lhs = 10*((p-g)*(p*p-g*g-4)+(2*g-p)*(p*p-4))
            rhs = 3*p*p*(4*g-p)
            require(16*(lhs-rhs) == (10*g+5*p)*(4*g-3*p)**2+(3*p-2*g)*p*p-640*g)
            require(lhs >= rhs)
            for j in (0, 1, 2, 8, p//8-1):
                a = p*(2*j+9)+(2*g-p)*(8*j+22)
                require((4*g-p)*(10*j+31)-3*a == 8*(j+1)*(p-g))
                tests += 1
    return tests


def base(k, j, d):
    p, t = k+1, max(j+1, 3)
    r = p-2*(2*j+2)
    if d == 8:
        return r*(k*k-1-4*(4*t+6)*p)
    if d == 9:
        return r*(p*p-9-9*(2*t+3)*p)
    require(d == 60)
    return r*(9*p*p-20*(10*j+31)*p)


def check(K, L, M, d, expected):
    require(288*M+560 <= 31*K and 2*L <= K+1)
    w = list(range(L, 0, -1)) + [0]*(M-L)
    A = sum(w)
    cost = sum(K*u*u+16*A*i*u for i, u in enumerate(w))
    cost += sum(4*min(i, j)*u*v for i, u in enumerate(w) for j, v in enumerate(w))
    test = 0
    for j in range(M):
        fee = (174*K-16*(54+168*j))*A-384*K*w[j]
        v = base(K, j, d)
        require(fee >= 0 and v >= 0)
        test += fee*v
        for k in (*range(K, 2*K), 10**12):
            require(k**3*v <= K**3*base(k, j, d))
    excess = A*test-512*d*K**3*cost
    require(excess == expected > 0)
    return excess


def coverage(k):
    return (k % 2 == 0 or k >= 482 or (k % 4 == 3 and k >= 428) or
            any(k >= K and (k+1) % r == 0 for K, _, _, r, kind in PREVIOUS
                if kind == "divisor"))


if __name__ == "__main__":
    print("Omissions, sites, pairs, eliminations", lost_pairs(), sites(), pairs(), elimination())
    for row in CASES:
        print("Threshold and excess", row[0], check(*row))
    require(432 % 3 == 0 and 486 % 3 == 0)
    cases = tuple(original())
    count = sum(map(coverage, cases))
    require(all(coverage(k) or not earlier(k) for k in cases))
    require((count, len(cases)) == (1639, 1724))
    print("Analytically formalized among the original cases", count, "of", len(cases))
    print("New lengths", *(k for k in cases if coverage(k) and not earlier(k)))
