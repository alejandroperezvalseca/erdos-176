"""Convierte una propuesta numérica simetrizada en un certificado entero independiente."""

import os
from math import isqrt

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import argparse
from pathlib import Path

import numpy as np
from scipy.linalg import eigvalsh
from scipy.sparse import csr_matrix, vstack


def cargar(ruta):
    """Los primeros n pesos corresponden a los vectores coordenados, luego a las AP."""
    with np.load(ruta) as z:
        n = z["X"].shape[0]
        w = z["ra"].copy()
        B = csr_matrix((z["Bd"], z["Bi"], z["Bp"]), shape=(len(w), n))
    B.sum_duplicates()
    B.eliminate_zeros()
    B.sort_indices()
    return B, w


def reflejar(B, w, k):
    n = B.shape[1]
    # El reflejo de cada progresión aparece en orden inverso dentro de su paso.
    start = n
    for d in range(1, (n - 1) // (k - 1) + 1):
        m = n - (k - 1) * d
        bloque = w[start : start + m]
        bloque[:] = (bloque + bloque[::-1]) / 2
        start += m
    w[:n] = (w[:n] + w[:n][::-1]) / 2
    P, E = B[:start], B[start:]
    w2 = np.concatenate([w[:start], w[start:] / 2, w[start:] / 2])
    return P, vstack([E, E[:, ::-1]], format="csr"), w2


def extraer(ruta, destino, k=None, ajuste=6):
    B, w = cargar(ruta)
    if k is None:
        k = (isqrt(4 * B.shape[1] - 7) + 1) // 2
    if k * (k - 1) + 2 != B.shape[1]:
        raise ValueError("La longitud y k no corresponden")
    P, E, w = reflejar(B, w, k)
    n, m = P.shape[1], P.shape[0]
    E.sort_indices()
    if np.any(w[m:] > 0):
        raise ValueError("Pesos de paridad con signo incorrecto")
    H = (P.T @ P.multiply(w[:m, None]) + E.T @ E.multiply(w[m:, None])).toarray()
    # Corregir la matriz en una dirección cuyo coste en una coloración válida es conocido.
    M = (P.T @ P).toarray() + ajuste * np.eye(n)
    v = eigvalsh(H, M)[0]
    coste = m + ajuste * n
    a = w.sum() / coste
    if not v > a:
        raise ValueError(
            f"No hay margen en esta dirección. Mínimo {v}, coste medio {a}"
        )
    w[:m] -= (v + a) / 2
    w[:n] -= ajuste * (v + a) / 2
    escala = 1.0e9 / (v - a)
    with destino.open("w") as f:
        print(k, n, file=f)
        for t in np.concatenate([w[n:m], w[:n]]):
            print(round(t * escala), file=f)
        for i, t in enumerate(w[m:]):
            peso = round(t * escala)
            if peso:
                j = slice(E.indptr[i], E.indptr[i + 1])
                linea = [
                    valor
                    for idx, c in zip(E.indices[j], E.data[j])
                    for valor in (idx, int(c))
                ]
                print(peso, *linea, file=f)
    print(
        f"Propuesta numérica para k={k}, N={n}, margen {v - a:.6g}. Falta comprobar los enteros."
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("entrada", type=Path)
    p.add_argument("salida", type=Path)
    p.add_argument("--k", type=int)
    p.add_argument("--ajuste", type=int, default=6)
    args = p.parse_args()
    extraer(args.entrada, args.salida, args.k, args.ajuste)
