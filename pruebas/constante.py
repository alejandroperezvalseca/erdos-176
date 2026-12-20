"""Comprobaciones exactas de la nota sobre 39/20. No sustituyen la prueba general."""

from fractions import Fraction as Q
from itertools import product

C = Q(39, 20)


def techo(n, d):
    return (n + d - 1) // d


def T(b):
    return (b**3 - b) // 6


def F(t):
    return (C - Q(3, 5) * t * t) * (1 - t) - t + Q(23, 50) * t * t / C


def I(z):
    return (1 - z) / 2 + z**2 / 4 - z**3 / 20


def cobertura(q, d):
    """El prefijo de coeficientes solo cambia en los puntos id+2q.
    En cada zona el máximo del peso es el del extremo más próximo al centro."""
    n = techo(39 * q * q, 20) + 6 * q + 2
    A = 3 * q + techo(3 * d * d, 10)
    B = n - 2 * A
    assert 60 * B >= 101 * q * q
    count = 0
    for r in range(1, q):
        h = q - r
        u_max = (B - r * d) // 2
        # Por reflexión, basta la mitad izquierda. Solo recorta el primer extremo.
        assert n - (A + u_max) - q * d >= 2 * q
        s = 0
        for i in range(h + 1):
            s += q * r + 2 * i * (h - i)
            u = u_max if i == h else min(u_max, 2 * q + (i + 1) * d - 1 - A)
            if u < 1:
                continue
            assert 3 * s * B * B >= 4 * q * q * h * u * (B - u - r * d), (q, d, r, i, u)
            count += 1
            if u == u_max:
                break
    return count


def comprobar(q):
    n = techo(39 * q * q, 20) + 6 * q + 2
    W = sum(T(n - q * d) for d in range(1, (n - 1) // q + 1))
    sup = q * (q + 1) // 2 * T(n) - q * W
    if q <= 40:
        assert sup < 0
        return
    assert sup < C**3 * q**8 / 480 * (1 - Q(28, q))
    total = Q()
    escalones = Q()
    for d in range(1, 2 * q // 3 + 1):
        t = Q(d, q)
        B = n - 6 * q - 2 * techo(3 * d * d, 10)
        beta = Q(q * d, B)
        assert beta <= Q(2, 5)
        U = sum((q - r) * T(B - d * r) for r in range(1, q))
        assert U >= Q(B**3 * q * q, 6) * (I(beta) - Q(1, 2 * q) - Q(1, 2 * B * B))
        lower = Q(4 * q * q, 3 * B * B) * (d + 1) * (U - Q(d * q, 2) * T(B))
        paso = Q(q**6, 9) * (d + 1) * (F(t) - Q(3, q))
        assert lower >= paso
        escalones += max(0, paso)
        total += max(0, lower)
    assert total >= escalones >= Q(q**8, 9) * (Q(22081, 157950) - Q(2, q)) > sup


def segundo_momento():
    # Comparación directa del momento con tres factores para todas las coloraciones pequeñas.
    casos = 0
    for n in range(4, 13):
        for d in range(1, min(5, n - 1)):
            for q in range(2, min(6, n)):
                aps = [
                    (range(a, a + (d + 1) * r, r), (q - r) * a * (n - a - d * r))
                    for r in range(1, q)
                    for a in range(1, n - d * r)
                ]
                base = (d + 1) * (2 * sum(w for _, w in aps) - d * q * T(n))
                for vals in product((-1, 1), repeat=n - 2):
                    f = (0, 1) + vals
                    assert (
                        2 * sum(w * sum(f[i] for i in p) ** 2 for p, w in aps) >= base
                    )
                    casos += 1
    return casos


if __name__ == "__main__":
    a = Q(2, 3)
    J = (
        C * a**2 / 2
        - (C + 1) * a**3 / 3
        + (-Q(3, 5) + Q(23, 50) / C) * a**4 / 4
        + Q(3, 5) * a**5 / 5
    )
    assert J == Q(22081, 157950)
    K = 9 * C**3 / 480
    assert J > K and 28 * K > 2
    assert 535**2 < 4 * 400 * 216
    print("Diferencia entre constantes", J - K, flush=True)
    print("Momentos comprobados", segundo_momento(), flush=True)
    print(
        "Pesos de cobertura comprobados",
        sum(
            cobertura(q, d)
            for q in [*range(2, 51), 60, 80, 100, 150, 200]
            for d in range(1, 2 * q // 3 + 1)
        ),
        flush=True,
    )
    qs = [*range(1, 131), 150, 200, 300, 500, 700, 1000, 1500, 2000]
    for q in qs:
        comprobar(q)
    print("Cotas finitas comprobadas para", len(qs), "valores de q hasta", max(qs))
