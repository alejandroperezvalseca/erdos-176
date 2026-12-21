"""Independent finite tests for the periodic averages, the row identity and the exposed windows."""

from fractions import Fraction
from itertools import product
from random import Random

from large import require


def tables(k, f, u):
    p, q = k+1, k-1
    v = [sum(f[b:-1:p]) for b in range(p)]
    w = sum(q*q-t*t for t in v)
    a = sum(u)
    K, G = {}, {}
    for d in range(p):
        for b in range(p):
            K[b, d] = sum(t*(v[(b+j*d) % p]+v[(b-(j+1)*d) % p])
                          for j, t in enumerate(u))
            # Sum the odd differences before applying the weights.
            G[b, d] = sum(t*sum(v[(b-i*d) % p]-v[(b+i*d) % p] for i in range(1, j+1))
                          for j, t in enumerate(u))
    for (b, d), y in K.items():
        prev = (b-d) % p
        require(y == K[prev, (-d) % p] and abs(y) <= 2*a*q)
        require(G[b, d] == -G[b, (-d) % p])
        require(G[b, d]-G[prev, d] == a*(v[b]+v[prev])-y)
    for d in range(p):
        require(not sum(v[b]*G[b, d] for b in range(p)))
    return v, w, a, K, G


def check(k, f, u):
    n, p, q = k*k, k+1, k-1
    v, w, a, K, G = tables(k, f, u)
    sites = [(b, d) for d in range(1-k, k) if d
             for b in range(max(-k*d, 0), min(n, n-k*d))]
    require(len(sites) == n*q)
    field = set(sites)
    border = set()
    exposure = row = total = space = shift = 0
    pair = moment = q_outer = diff = rest = 0
    mixed = sums = 0
    values = [(q*t-v[x % p]) if x < n-1 else 0 for x, t in enumerate(f)]
    def outer(x, d):
        return values[x-d] if 0 <= x-d < n-1 and x+k*d < n-1 else 0
    ZZ = ZD = ZJ = ZK = DD = JJ = KK = DJ = DK = JK = 0
    for x, d in sites:
        b, r = x % p, d % p
        z = sum(f[x+i*d] for i in range(p))
        y = x+k*d
        D, J, Y = values[x]+values[y], outer(x, d)+outer(y, -d), K[b, r]
        moment += (6*a*q*z-4*a*D+a*J-3*Y)**2
        ZZ += z*z
        ZD += z*D
        ZJ += z*J
        ZK += z*Y
        DD += D*D
        JJ += J*J
        KK += Y*Y
        DJ += D*J
        DK += D*Y
        JK += J*Y
        pair += outer(x, d)*values[y]
        q_outer += outer(x, d)**2
        diff += (values[x]-outer(x, d))*z
        if not 0 <= x+p*d < n-1:
            rest += values[x]*z
        mixed += z*(a*(v[b]+v[y % p])-Y)
        sums += f[x]*z
        space += K[b, r]**2
        total += z*(G[b, r]-G[(b-r) % p, r])
        row += f[x]*G[b, r]
        if 0 <= y+d < n:
            require((y+d, -d) in field)
            continue
        key = (b if y else 0, r)
        require(key not in border and key[1])
        border.add(key)
        exposure += (z-f[x])*G[b, r]
        shift += not y
        require(abs(G[b, r]-G[key]) <= (0 if y else 4*a*q))
    require(len(border) == k*q and shift == q)
    require(total == 2*(row+exposure) == mixed)
    require(q_outer == (q-1)*q*w and pair == -q*w and diff == q*w+rest)
    require(moment == expand(a, q, (ZZ, ZD, ZJ, ZK, DD, JJ, KK, DJ, DK, JK)))
    require(ZZ-2*sums == sum((sum(f[x+i*d] for i in range(1, p)))**2-1
                               for x, d in sites))
    require(abs(DK) <= 4*a*q*w and abs(JK) <= 8*a*q*w)
    require(row == -sum(t*G[x % p, k-x//k] for x, t in enumerate(f)))
    require(space <= q*sum(y*y for (_, r), y in K.items() if r))
    E = [q*t-v[x % p] for x, t in enumerate(f)]
    coef = sum(t*t for t in E)+sum(v[b]**2 for b in range(1, p))
    require(coef <= q*w+4*q*q+sum(t*t for t in v))
    require((q*row)**2 <= coef*sum(t*t for t in G.values()))
    row_l1 = sum(abs(t) for t in G.values())
    require((q*(row+row_l1))**2 <= ((k*k+4*k+8)*q*q+3*q*w)*sum(t*t for t in G.values()))
    return len(field), len(border)


def expand(a, q, products):
    # Direct expansion for the coefficients (6aq, -4a, a, -3).
    zz, zd, zj, zy, dd, jj, yy, dj, dy, jy = products
    return (36*a*a*q*q*zz+16*a*a*dd+a*a*jj+9*yy
            -48*a*a*q*zd+12*a*a*q*zj-36*a*q*zy
            -8*a*a*dj+24*a*dy-6*a*jy)


def constants(k, u, w, c, d):
    p, q, a = k+1, k-1, sum(u)
    e = p*q*q-w
    left = sum(x*x for x in u)
    tails = [sum(u[i+1:]) for i in range(len(u))]
    right = sum(x*x for x in tails)
    cap = q*((2*p*left-4*a*a)*e+16*p*p*a*a)
    flux = 2*p*e*right+8*p*p*sum(tails)**2
    cost = c*c*((k*k+4*k+8)*q*q+3*q*w)+d*d*flux+8*c*d*a*p*q*q
    # Assign formal values that saturate the scalar inequalities.
    # No existence of a signing attaining them is required.
    zz, zd = k*k, p*q
    zj = zd-2*q*w
    zy = a*q*zz-a*zd-Fraction(cost, c*d*q)-8*a*q*q
    dd, jj = 2*q*(q+3)*w, 4*q*(q-1)*w
    vals = (zz, zd, zj, zy, dd, jj, cap, -12*q*w, 4*a*q*w, -8*a*q*w)
    result = 36*a*(cost+8*c*d*a*q**3)+c*d*(4*a*a*q*(3*q+83)*w+9*cap)
    require(c*d*expand(a, q, vals) == result)


def main():
    rng = Random(176)
    fields = edges = words = 0
    for k in range(2, 36):
        samples = (product((-1, 1), repeat=k*k) if k <= 3 else
                   (rng.choices((-1, 1), k=k*k) for _ in range(4)))
        for f in samples:
            u = rng.choices(range(11), k=max(3, k//2))
            r, s = check(k, f, u)
            fields += r
            edges += s
            words += 1
    for k in range(3, 1003):
        constants(k, rng.choices(range(1, 200), k=min(k//2, 34)),
                  rng.randrange((k+1)*(k-1)**2+1), rng.randrange(1, 1000), rng.randrange(1, 1000))
    print("Scalar comparisons", 1000)
    print("Signings, directed progressions and exposed windows", words, fields, edges)


if __name__ == "__main__":
    main()
