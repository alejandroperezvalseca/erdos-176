"""Contrasta directamente el contraejemplo para el primo 31, sin dependencias."""

from collections import Counter
from math import isqrt


def comprobar(k, n):
    patron = [1] * ((k + 1) // 2) + [-1] * ((k + 1) // 2)
    if k < 3 or len(patron) != k + 1:
        raise ValueError("Se necesita una longitud impar de al menos tres")
    signos = (patron * (n // (k + 1) + 1))[:n]
    conteo = Counter()
    for d in range(1, (n - 1) // (k - 1) + 1):
        for a in range(n - (k - 1) * d):
            s = sum(signos[a + j * d] for j in range(k))
            if abs(s) != 1:
                raise ValueError(f"Suma {s} con inicio {a + 1} y paso {d}")
            conteo[s] += 1
    print(f"k={k}, N={n}, {conteo.total()} progresiones, {dict(conteo)}")
    return conteo


if __name__ == "__main__":
    p = 31
    if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        raise ValueError("El candidato debe ser primo")
    comprobar(p, p * (p - 1) + 2)
    if comprobar(p, p * p - 1) != {-1: 7440, 1: 7440}:
        raise ValueError("Recuento inesperado")
    for k in (3, 7, 15, 63):
        comprobar(k, k * k - 1)
