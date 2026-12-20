"""Exact finite-difference checks for notes/quartic.md. Standard library only.

Coefficients in the binomial polynomial basis are forward differences at zero.
The degree bounds in the note make the grids here exhaustive for the identities.
"""

from functools import cache
from itertools import product
from math import comb


def indices(dim, degree):
    if dim == 0:
        yield ()
    else:
        for i in range(degree + 1):
            for rest in indices(dim - 1, degree - i):
                yield (i, *rest)


def check(name, polynomial, dim, degree, strict=False):
    value = cache(polynomial)
    count = positive = 0
    for alpha in indices(dim, degree):
        coeff = 0
        for beta in product(*(range(i + 1) for i in alpha)):
            factor = (-1) ** (sum(alpha) - sum(beta))
            for i, j in zip(alpha, beta):
                factor *= comb(i, j)
            coeff += factor * value(*beta)
        if coeff < 0 or (strict and sum(alpha) == 0 and coeff == 0):
            raise ArithmeticError((name, alpha, coeff))
        count += 1
        positive += coeff > 0
    print(f"{name}: {count} coefficients, {positive} positive, {count - positive} zero")


def correction(p, A, B, D, m, r):
    return p * p * (D - A) * (2 * B + (2 * p + 3 * m + 2 * r) * D)


def residual(l, m, p, R, A, B, D):
    r = R + 1
    q = l + m + p + r
    n = A + B + (q + m) * D
    value = 0
    for j in range(m + 1):
        i = l + j
        a, b = A + (m - j) * D, B + j * D
        u = i * (i + r)
        v = (q - i) * (q - i - r)
        c = q * q - u - v
        value += (c * (n * n + (n - 2 * a) * (n - 2 * b))
                  - 2 * u * b * (n - b) - 2 * v * a * (n - a))
    boundary = correction(p, A, B, D, m, r) + correction(l, B, A, D, m, r)
    return value - (m + 1) * boundary


def component(name):
    def coefficient(l, m, p, R):
        def f(a, b, d):
            return residual(l, m, p, R, a, b, d)
        if name == "AB":
            return f(1, 1, 0)
        if name == "AD":
            return f(1, 0, 1) - f(0, 0, 1)
        if name == "BD":
            return f(0, 1, 1) - f(0, 0, 1)
        if name == "DD":
            return f(0, 0, 1)
        raise ValueError(name)
    return coefficient


def mass_gap(A, z, R):
    q = R + 2
    v = q + z
    n = A + v

    def U(t):
        return (10 * n * n - 5 * n * t) * (t**3 - t) + t**5 - t

    def F(t):
        return 5 * t * U(t) - (n - t) * (5 * n - 2 * t) * t**4

    return 9 * q * (U(v) + U(z)) - F(v) + F(z)


if __name__ == "__main__":
    for term in ("AB", "AD", "BD", "DD"):
        check(term, component(term), 4, 5)
    check("mass", mass_gap, 3, 6, strict=True)
