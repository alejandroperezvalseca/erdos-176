"""Rational reconstruction of the final comparisons.

The main calculation groups by step. Here each column is visited by site,
and losses are counted by the admissible intervals of signed steps. The
cyclic contributions enumerate the two column counts separately.
"""

from fractions import Fraction as R
from itertools import accumulate
from math import ceil, floor

from kernel_audit import root, slow_missing
from large import require
import profile_bound as main


def missing_at_x(k, i, j, x):
    # All d in D_x, less the ones for which x + (k-i-j)d is in A_i.
    z = k-i-j
    a = max(-(x//k), -((x-(k+1)*i)//z))
    b = min(k-1-x//k, (k*k-2-(k+1)*i-x)//z)
    return k-(b+1-a)


def missing_at_y(k, i, j, y):
    # Inside A_i, count the admissible d and subtract the ones with y-kd valid.
    z = k-i-j
    lo = max((y-(k+1)*(k-1-j))//z+1, -(y//(i+j)))
    hi = min((y-(k+1)*j)//z, (k*k-1-y)//(i+j))
    if hi < lo:
        return 0
    kept = min(hi, y//k)-max(lo, y//k+1-k)+1
    return hi-lo+1-max(0, kept)


def occupations(k, j, weights):
    """Use one column at a time and order each list of site losses."""
    radius = len(weights)-1
    s, p = k-1-2*j, k+1
    worst = [0]*(s//2+1)
    first = [(i, (1 if i == j else 2)*weights[i]*(k-1-2*i))
             for i in range(1, j+1)]
    second = [(u, (1 if u == j else 2)*weights[u]*(k-1-2*u))
              for u in range(j, radius+1)]
    for residue in range(p):
        penalties = []
        for pos in range(p*j+residue, p*(k-1-j), p):
            v = sum(w*missing_at_x(k, i, j, pos) for i, w in first)
            v += sum(w*missing_at_y(k, j, u, pos) for u, w in second)
            penalties.append(v)
        pref = list(accumulate(sorted(penalties), initial=0))
        for m in range(1, s//2+1):
            # Lower values on the s-m majority sites, higher values on m sites.
            minor = (s-m)*(pref[s]-pref[s-m])
            major = m*pref[s-m]
            worst[m] = max(worst[m], 2*(minor+major))
    return worst


def local_scores(k, j, weights, Q):
    s, p = k-1-2*j, k+1
    w = R(weights[j], Q)
    near = 2*w*w*(k-1)*s+4*w*sum(R(weights[i]*(k-1-2*i), Q) for i in range(1, j))
    far = 2*w*w*s+4*w*sum(R(weights[i]*(k-1-2*i), Q) for i in range(1, j))
    penalty = occupations(k, j, weights)
    table = []
    for m in range(s//2+1):
        t = s-2*m
        var = 4*m*(s-m)
        correlation = (s-t)*(R((s+t)**2, 2)-(s+2)*t-4*j*j)
        correlation -= (2*j+R(10, 3))*var
        score = 4*w*correlation-(near+far)*var-4*w*R(penalty[m], Q)
        require(score >= 0)
        table.append(score)
    return table


def cycle(k, j, scores, slope, den):
    p, s = k+1, k-1-2*j
    residual = [scores[min(i, s-i)]-slope*4*i*(s-i) for i in range(s+1)]
    require(min(residual) >= 0)
    axis, best = None, {}
    for x in range(s+1):
        for y in range(s+1-x):
            if x+y == 0 or abs(x-y) > 2+2*j:
                continue
            value = residual[x]+residual[y]
            if abs(2*x-s) <= 2+2*j and abs(2*y-s) <= 4+2*j:
                axis = value if axis is None else min(axis, value)
            if x+y not in best or value < best[x+y]:
                best[x+y] = value
    require(axis is not None)
    if p % 4 == 0:
        choices = [(R(3, 4)*(p*p//2-1)-3*(2*j+4)*p,
                    lambda x: 3*x+2*min(x, p//2)+2*min(2*x, p//2))]
    else:
        require(p % 3)
        choices = [(ceil(R(p*p, 9)-1-(2*j+5)*p), lambda x: min(2*x, p)),
                   (ceil((R(p*p, 2)-2-(6*j+19)*p)/8), lambda x: x)]
    out = []
    for goal, price in choices:
        scale = min(value/price(key) for key, value in best.items())
        floor_bound = max(goal*scale, axis+max(0, goal-price(s))*scale)
        out.append(ceil(floor_bound*den))
    return R(min(out), den)


def lower(k):
    weights = [36*(12-r) for r in range(12)]
    Q = 1100*(k-1)
    den = 3*Q**2
    fee, lines = R(0), []
    for j in range(1, 12):
        s = k-1-2*j
        scores = local_scores(k, j, weights, Q)
        rate = min(scores[i]/(4*i*(s-i)) for i in range(1, s//2+1))
        slope = R(floor(rate*den), den)
        const = cycle(k, j, scores, R(0), den)
        affine = cycle(k, j, scores, slope, den)-slope*(8*j*(k+1)*s)
        lines.append((const, affine, slope))
        fee += R(8, 3)*R(weights[j], Q)*s*slow_missing(k, j)
    return lines, fee, den


def upper(k, start, end):
    p, q = k+1, k-1
    V = ceil(R(end, q))+4
    L = V-2
    v = ceil(p-R(start, q*q))
    a = max(0, floor((R(start, q*q)-3)/2))
    b = k+4
    norm = 2*(q-1)*V+2*(a+b)*L-2*a*b*(k+2)
    alpha, beta = R(2, 3), R(1, 6)
    result = (-4*beta*start+alpha**2*(2*(q-1)*V+20*k)+beta**2*norm
              +4*alpha*beta*(6*L+2*V)+4*alpha*(2*k+L)+4*beta*(2*k+2*L))
    c = root(k*q)+root(V+v)
    def smoothing(m):
        return ceil(k*(R(p, 2*m)-R(7, 8))*v)+ceil(R(4*m*(m-1)*c*c, k))
    return ceil(result)+min(map(smoothing, range(2, p//16+1)))+ceil(R(4*k*p*p, q*q))+8*q


def check(k):
    lines, fee, den = lower(k)
    program, fee2, den2 = main.terms(k)
    require(fee2 == fee*den and den2 == den)
    require([[item*den for item in row] for row in lines] == [list(t) for t in program], k)
    high = (k+1)*(k-1)**2
    # Cover all integer values by a separate loop using rational prices.
    size = ceil(R(high+1, 8192))
    margin = None
    for start in range(0, high+1, size):
        end = min(start+size-1, high)
        profit = sum(max(c, a+b*start) for c, a, b in lines)-fee
        cost = upper(k, start, end)
        require(cost == main.upper(k, start, end))
        gap = (profit-cost)*den
        margin = gap if margin is None else min(margin, gap)
    require(margin == main.gap(k) and margin > 0, k, margin)
    return margin


if __name__ == "__main__":
    for k in (207, 211, 213, 217, 225, 231, 235, 241):
        print(k, check(k))
