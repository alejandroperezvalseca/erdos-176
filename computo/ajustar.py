"""Reajusta los multiplicadores para obtener margen en ambos subespacios de reflexión."""

import os
from math import isqrt

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import sys
import time

import numpy as np
from buscar import model
from scipy.optimize import minimize
from scipy.sparse import csr_matrix


def ajustar(file, out, mi=320):
    D = np.load(file)
    n = D["X"].shape[0]
    w = D["ra"].copy()
    B = csr_matrix((D["Bd"], D["Bi"], D["Bp"]), shape=(len(w), n))
    p = (isqrt(4 * n - 7) + 1) // 2
    if p * (p - 1) + 2 != n:
        raise ValueError("Longitud incorrecta")
    L = n + model(p, n).shape[0]
    Bt = B.T.tocsr()
    M = (B[:L].T @ B[:L]).toarray() + 6 * np.eye(n)
    c = L + 6 * n
    # Se trabaja en las dos partes de la matriz simetrizada.
    Ue = np.eye(n)[:, : ((n + 1) // 2)]
    Uo = np.eye(n)[:, : n // 2]
    Ue = Ue + Ue[::-1, :]
    Uo = Uo - Uo[::-1, :]
    roots = []
    for U in [Ue, Uo]:
        lam, V = np.linalg.eigh(U.T @ M @ U)
        roots.append((U @ V) / np.sqrt(lam))
    scale = c / max(w @ w, 0.00001)
    print("scale", scale)
    w *= scale
    calls = 0
    start = time.time()

    def obj(w):
        # El objetivo suma los cuadrados de los autovalores por debajo del margen.
        # Las filas de paridad tienen peso no positivo durante toda la optimización.
        nonlocal calls
        H = (Bt @ B.multiply(w[:, None])).toarray()
        shift = w.sum() / c + 0.04
        g = np.zeros_like(w)
        val = 0.0
        m0 = 1.0e10
        for U in roots:
            lam, V = np.linalg.eigh(U.T @ H @ U)
            m0 = min(m0, lam[0] - w.sum() / c)
            r = (lam - shift)[lam < shift]
            val += r @ r
            if not len(r):
                continue
            X = B @ (U @ (V[:, : len(r)] * np.sqrt(-r)))
            g -= 2 * np.einsum("ij,ij->i", X, X)
            g -= 2 * r.sum() / c
        calls += 1
        if calls % 25 == 0 or calls == 1 or m0 > 0:
            print(calls, round(time.time() - start, 1), val, m0, flush=True)
        if m0 > 0.001:
            np.savez(
                out,
                X=D["X"],
                ra=w,
                Bi=B.indices,
                Bp=B.indptr,
                Bd=B.data,
                keys=D["keys"],
            )
            raise StopIteration
        return val, g

    try:
        r = minimize(
            obj,
            w,
            method="L-BFGS-B",
            jac=True,
            bounds=[(None, None)] * L + [(None, 0.0)] * (len(w) - L),
            options={"maxiter": mi, "maxcor": 8, "ftol": 1.0e-14, "gtol": 1.0e-10},
        )
        raise ValueError(
            f"No se encontró margen tras {r.nit} iteraciones. Residuo {r.fun}"
        )
    except StopIteration:
        print("Pesos candidatos guardados")


if __name__ == "__main__":
    ajustar(sys.argv[1], sys.argv[2], *map(int, sys.argv[3:]))
