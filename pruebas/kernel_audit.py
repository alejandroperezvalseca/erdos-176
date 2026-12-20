"""Independent identities and rational checks for notes/kernel.md."""

from fractions import Fraction as R
from math import ceil, floor, gcd, isqrt
from random import Random

from kernel import gap, missing
from large import require
from twin_audit import rational_strip, triangular


def kernels(k, m, f):
    """Use one common integer denominator for all periodic vectors."""
    p, q, n, tau = k+1, k-1, k*k, m*(m-1)
    weights = [(m-1)**i*m**(p-i)+m**i*(m-1)**(p-i) for i in range(p)]
    h = sum(weights)
    den = 2*q*h
    v = [sum(f[b:n-1:p])*2*h for b in range(p)]
    e = [x*den-v[i % p] for i, x in enumerate(f)]
    w = q*sum(y*y for y in e[:-1])//(den**2)
    require(w == sum(q*q-sum(f[b:n-1:p])**2 for b in range(p)))
    smooth, grad, energy = {}, {}, 0
    for d in range(1, p):
        y = [(v[a]+v[a-d])//2 for a in range(p)]
        row = [sum(t*y[(x-i*d) % p] for i, t in enumerate(weights))//h
               for x in range(p)]
        g = [tau*(row[a]-row[(a+d) % p]) for a in range(p)]
        smooth[d], grad[d] = row, g
        require(sum(x*z for x, z in zip(v, g)) == 0)
        for a in range(p):
            require(g[a]-g[a-d]+row[a] == y[a] and abs(row[a]) <= den)
            energy += row[a]*y[a]
    for d in range(1, p):
        require(all(a+b == 0 for a, b in zip(grad[d], grad[p-d])))
    cost = sum(x*x for col in smooth.values() for x in col)
    mass = sum(x*x for col in grad.values() for x in col)
    require(tau*energy == tau*cost+mass)
    # Complete the sum with the nonnegative terms at d=k.
    edge = sum(grad[d][-1-a]**2+grad[d][a+1]**2
               for d in range(1, p) for a in range(d))
    require(edge == mass+sum(g[d]**2-g[0]**2 for d, g in grad.items()))

    # All identities here also hold on unbalanced words.
    lhs = actual = diff = exterior = 0
    for d in range(1, k):
        for a in range(n-k*d):
            z = sum(f[a:a+p*d:d])
            actual += 2*smooth[d][a % p]**2
            lhs += z*(v[a % p]+v[(a+k*d) % p]-2*smooth[d][a % p])
            for start, step in ((a, d), (a+k*d, -d)):
                diff += z*(e[start]-(e[start-step] if 0 <= start-step < n else 0))
                if not 0 <= start+p*step < n:
                    exterior += z*e[start]
    require(actual <= k*cost)
    diag = sum(x*grad[i//k+1][i % p] for i, x in enumerate(f))
    border = sum(sum(f[n-1-r::-d][:k])*grad[d][d-r]
                 -sum(f[r:r+k*d:d])*grad[d][r-d]
                 for d in range(1, k) for r in range(d))
    require(lhs == 2*(diag+border), k)
    pairs = sum(e[x]*(f[x]-f[y]) for b in range(p)
                for x in range(b, n, p) for y in range(b, n, p))
    require(diff == exterior+pairs and pairs >= w*den)
    return energy, den, sum(x*x for x in v)


def test_kernels():
    rng = Random(176)
    for k in (3, 5, 7, 9, 15, 17, 25, 31, 41):
        n = k*k
        for m in (2, 4, 7):
            for f in (rng.choices((-1, 1), k=n), [1]*n, [(-1)**i for i in range(n)]):
                kernels(k, m, f)
    for k in (31, 63, 95):
        p, q = k+1, k-1
        half = rng.choices((-1, 1), k=p//2)
        word = half+[-x for x in half]
        f = word*q+[1]
        if p & (p-1):
            # Here every full residue sum has magnitude two.
            f = word*(q//2+1)+[-x for x in word]*(q//2-1)+[1]
        for m in (2, p//16):
            energy, den, v = kernels(k, m, f)
            for d in range(1, p):
                step = gcd(d, p)
                for a in range(step):
                    require(abs(sum(f[a:k*k-1:step])) <= 2*p//step)
            require(energy <= (R(p, 2*m)-R(7, 8))*v+R(4*p*p, q*q)*den**2)


def root(x):
    return isqrt(x)+(isqrt(x)**2 != x)


def slow_missing(k, j):
    p, q, n = k+1, k-1, k*k
    total = 0
    for x in range(j*p, (j+1)*p):
        for a in (x, n-2-x):
            c = a//k
            total += max(0, q-c-a//(j+1))+max(0, c-(n-1-a)//(j+1))
    return total


def independent(k):
    p, q, t, scale = k+1, k-1, k*(k-1), 10**5
    bottom = rational_strip(k, 0)
    top = min(p*q*q, 2*min(triangular(k, l) for l in range(1, isqrt(k)+2)))
    if bottom > top:
        return bottom-top
    terms = []
    prev = 0
    for j in range(1, p//4):
        s = q-2*j
        score = R(isqrt(2*p*s*scale**2)-ceil(R(10*scale, 3)), scale)-p-2*j-prev
        weight = R(floor(scale*score/s), scale*q)
        if weight <= 0:
            break
        miss = slow_missing(k, j)
        require(miss == missing(k, j), k, j)
        fee = R(ceil(R(2*scale*s*miss, 3)), scale)
        terms.append((weight*(2*score-q*s*weight), 2*weight*fee,
                      rational_strip(k, j), 8*p*j*s))
        prev += R(ceil(s*weight*scale), scale)
    width = ceil(R(top-bottom+1, 128))
    best = None
    for start in range(bottom, top+1, width):
        end = min(start+width-1, top)
        l = ceil(R(end, q))
        v = p-floor(R(start, q*q))
        a, b = R(2, 3), R(1, 6)
        bound = (a*a*(2*(q-1)*(l+4)+20*k)+b*b*4*q*(l+4)-4*b*start
                 +4*a*b*(6*(l+2)+2*(l+4))+4*a*(2*k+l+2)+4*b*(2*k+2*(l+2)))
        c = root(t)+root(l+4)+root(v)
        m = next((x for x in range(2, p//16) if
                  16*x*x*(x+1)*c*c >= k*k*p*v), p//16)
        cost = ceil(bound)+ceil(k*(R(p, 2*m)-R(7, 8))*v)+ceil(R(4*k*p*p, q*q))
        cost += ceil(R(4*m*(m-1)*c*c, k))+8*root(t*p)
        score = sum(d*max(z, start-u)-e for d, e, z, u in terms)
        g = (score-cost)*q*scale**2
        best = g if best is None else min(best, g)
    return best


if __name__ == "__main__":
    test_kernels()
    print("Cyclic kernels, paired boundaries and outside slots passed")
    for k in range(191, 818, 2):
        require(independent(k) == gap(k), k)
    print("All 314 comparisons reproduced with fractions")
