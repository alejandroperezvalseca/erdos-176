"""Direct integer and rational checks for the two excluded residue classes.

All inputs here are small. The proof for arbitrary N is in Erdos176/Sieve.
"""

from fractions import Fraction
from itertools import product
from math import gcd, lcm, prod

from large import require


def odd_squarefree(bound):
    """Trial division, with a special entry for the empty product."""
    factors = {}
    for d in range(1, bound + 1, 2):
        ps = []
        n = d
        for p in range(3, d + 1, 2):
            if n % p == 0:
                ps.append(p)
                n //= p
                if n % p == 0:
                    break
        if n == 1:
            factors[d] = ps
    return factors


def complete(bound):
    """Check all inner products over their least common periods."""
    factors = odd_squarefree(bound)
    rows = {d: [prod(2 - p * (x % p in (0, p-1)) for p in ps)
                for x in range(d)] for d, ps in factors.items()}
    for d, e in product(rows, repeat=2):
        period = lcm(d, e)
        dot = sum(rows[d][n % d]*rows[e][n % e] for n in range(period))
        expected = prod(2*p*(p-2) for p in factors[d]) if d == e else 0
        require(dot == expected, d, e, dot, expected)
    return rows, factors


def prefixes(rows, factors, length):
    """Use one common integer denominator for every prefix of the test."""
    Z = max(rows)
    denominator = lcm(*rows)
    mass = sum((denominator//d)*2**len(ps) for d, ps in factors.items())
    total, survivors = 0, 0
    for n in range(length):
        value = sum((denominator//d)*xs[n % d] for d, xs in rows.items())
        if gcd(n*(n+1), denominator) == 1:
            require(value == mass, Z, n)
            survivors += 1
        total += value**2
        require(survivors*mass**2 <= total)
        require(total <= (n+1)*mass*denominator + (Z+1)**4*denominator**2)


def harmonic(maximum):
    """Compute each product by direct enumeration of its ordered factors."""
    factors = odd_squarefree(maximum**2)
    for B in range(2, maximum + 1):
        odds = range(1, B, 2)
        H = sum(Fraction(1, i) for i in odds)
        good = sum(Fraction(1, i*j) for i, j in product(odds, repeat=2)
                   if i*j in factors)
        mass = sum(Fraction(2**len(ps), d) for d, ps in factors.items() if d <= B*B)
        require(H**2 <= 4*good and good <= mass, B)
        if B & (B-1) == 0:
            t = B.bit_length()-1
            require(t <= 4*H and t*t <= 64*mass)


def main():
    rows, factors = complete(65)
    prefixes(rows, factors, 4096)
    harmonic(80)
    for t in (7, 8, 30, 101, 1000):
        Z = 2**(2*t)
        N = 2**(400*t)
        require(Z >= 10000 and (Z+1)**4 <= N and Z**100*t*t <= N)
        require(2**(400*(t+1)) <= 2**(800*t))
    print(len(rows)**2, "complete-period inner products")
    print("4096 partial sums with exact integer denominators")
    print("79 harmonic lower bounds and five scale checks")


if __name__ == "__main__":
    main()
