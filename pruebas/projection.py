"""Independent exact checks for the finite projections in notes/projection.md."""

from fractions import Fraction as R
from math import isqrt

from large import require
from mirror import coverage as earlier
from square_audit import original


# First length, stride, count, number of slots, ramp multiplier, C, case.
BANDS = (
    (271, 4, 27, 11, 33, 3050, "even"),
    (293, 4, 33, 12, 33, 3100, "light"),
    (293, 4, 33, 10, 36, 2950, "heavy"),
    (179, 5, 8, 10, 30, 2500, 5),
    (209, 7, 11, 10, 33, 2800, 7),
    (285, 11, 13, 11, 33, 3100, 11),
)
U = tuple(round(100*R(12, 13)**i) for i in range(32))
A = sum(U)
P = sum(u*u for u in U)
Q = sum(min(i,j)*u*v for i,u in enumerate(U) for j,v in enumerate(U))
T = sum(i*u for i,u in enumerate(U))


def floor(k, j, case):
    p, s = k+1, k-1-2*j
    r, t = p-4*(j+1), max(3, j+1)
    if case == "even":
        return r*p*(p-16*t-26), 8
    if case == "light":
        return r*(p*p-9-(18*t+27)*p), 9
    if case == "heavy":
        return r*p*(9*p-620-200*j), 60
    require((k+1) % case == 0)
    return p*(s*s-4*case*case*(j+1)**2), case


def price(k, W, C):
    p, q = k+1, k-1
    E = p*q*q-W
    row = (k*k+4*k+8)*q*q+3*q*W
    flux = 2*p*E*Q+8*p*p*T*T
    shift = C*C*row+flux+8*C*A*p*q*q
    mass = q*((2*p*P-4*A*A)*E+16*p*p*A*A)
    return 36*A*(shift+8*C*A*q**3)+C*(4*A*A*q*(3*q+83)*W+9*mass)


def gain(k, j, v, B):
    p, s = k+1, k-1-2*j
    require(k*k <= (k-j)*(k+j+1))
    w = isqrt(128*p*s)-8*p-16*j
    # Compare against the three integer averages used by Lean.
    x = 11*k
    for _ in range(3):
        x = (x+128*p*s//x)//2
    require(x-(x*x > 128*p*s) == w+8*p+16*j)
    penalty = 4*sum((min(i, j)+1)*vi for i, vi in enumerate(v))-2*(j+1)*v[j]
    charge = B*v[j]*(3*w-88)-12*v[j]*(k*v[j]+penalty)
    edge = max(k-(j+1)**2, 0)
    loss = 16*B*v[j]*s*(edge*(edge+1)//(j+1))
    require(charge >= 0)
    return charge, loss


def check(k, M, t, C, case, floor_fn=floor, gain_fn=gain):
    """Integer allocation, then direct minimization over the breakpoints."""
    p, q, B = k+1, k-1, 100*(M-1)
    require(8*M <= p and 2*len(U) <= k)
    v = [0]+[t*(M-j) for j in range(1, M)]
    S = 6*C*A*A*q*q
    offset = B*B*k*price(k, 0, C)
    slope = B*B*k*price(k, 1, C)-offset
    d = floor_fn(k, 0, case)[1]
    charges = [gain_fn(k, j, v, B) for j in range(M)]
    y1 = S*charges[1][0]
    excess = -d*offset
    rows = []
    for j, (c, loss) in enumerate(charges):
        b, den = floor_fn(k, j, case)
        require(den == d)
        removed = 8*p*j*(q-j)
        y = y1 if j == 1 else slope-y1 if j == 2 else 0
        require(0 <= y <= S*c)
        excess += (S*c-y)*b-d*(y*removed+S*loss)
        rows.append((R(b,d), removed, c, loss))
    require(excess > 0)

    def margin(W):
        total = sum(c*max(b, W-z)-loss for b,z,c,loss in rows)
        return S*total-B*B*k*price(k, W, C)

    points = {R(0), R(p*q*q)}
    points.update(b+z for b,z,_,_ in rows if 0 <= b+z <= p*q*q)
    optimum = min(map(margin, points))
    require(excess == d*optimum)
    return excess, len(points), excess == d*optimum


def coverage(k):
    return (k % 2 == 0 or k >= 278 or (k % 4 == 3 and k >= 268) or
            any(k >= K and (k+1) % r == 0 for K, r in
                ((149, 3), (176, 5), (208, 7), (276, 11))))


def main():
    require((A, P, Q, T) == (1202, 67316, 7155813, 11229))
    tests = points = tight = 0
    for start, step, count, M, t, C, case in BANDS:
        values = []
        for k in range(start, start+step*count, step):
            excess, npoints, exact = check(k, M, t, C, case)
            tests += 1
            points += npoints
            tight += exact
            values.append((excess, k))
        print("Case, minimum excess and length", case, *min(values))
    require((tests, points, tight) == (125, 1606, 125))
    print("Scalar comparisons, breakpoints and sharp allocations", tests, points, tight)
    require(all(any((k+1) % d == 0 for d in (3, 5, 11)) for k in (281, 285, 289)))
    cases = tuple(original())
    count = sum(map(coverage, cases))
    require(all(coverage(k) or not earlier(k) for k in cases))
    require((count, len(cases)) == (1694, 1724))
    print("Analytically formalized among the original cases", count, "of", len(cases))
    print("Remaining lengths", *(k for k in cases if not coverage(k)))


if __name__ == "__main__":
    main()
