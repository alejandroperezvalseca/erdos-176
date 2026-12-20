"""Reproduce los pesos para la cota superior N(31,2) ≤ 961.

La búsqueda utiliza coma flotante. Las dos verificaciones de enteros y la
formalización en Lean solo necesitan el archivo de pesos de salida.
"""

import argparse
import os
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"

import numpy as np
from buscar import model
from scipy.linalg import eigvalsh
from scipy.optimize import minimize
from scipy.sparse import eye, vstack


def buscar():
    k = 31
    n = k**2
    dimension = 64
    B = vstack([eye(n), model(k, n)], format="csr")
    Bt = B.T.tocsr()
    M = (Bt @ B).toarray() + 9.0 * np.eye(n)
    lam, V = np.linalg.eigh(M)
    U = V / np.sqrt(lam)
    rng = np.random.default_rng(42)
    X = rng.standard_normal((n, dimension))
    X /= np.linalg.norm(X, axis=1)[:, None]
    Z = np.sqrt(lam)[:, None] * (V.T @ X)

    def evaluar(z):
        Y = B @ (U @ z.reshape(n, dimension))
        e = np.einsum("ij,ij->i", Y, Y) - 1
        return Y, e

    def objetivo(z):
        Y, e = evaluar(z)
        G = 4 * U.T @ (Bt @ (Y * e[:, None]))
        return e @ e, G.ravel()

    res = minimize(
        objetivo,
        Z.ravel(),
        method="L-BFGS-B",
        jac=True,
        options={"maxiter": 160, "maxcor": 8, "ftol": 1.0e-14},
    )
    _, w = evaluar(res.x)
    H = (Bt @ B.multiply(w[:, None])).toarray()
    H = (H + H[::-1, ::-1]) / 2
    v = eigvalsh(H, M, subset_by_index=[0, 0])[0]
    coste_medio = w.sum() / (B.shape[0] + 9 * n)
    # La corrección fija cae entre los extremos hallados durante la búsqueda.
    correccion = 0.0016
    if not coste_medio < -correccion < v:
        raise ValueError(f"No hay margen para la corrección. Intervalo {coste_medio}, {v}")

    # Reflejar las coordenadas y los inicios de cada paso por separado.
    inicio = 0
    for d in range(k + 2):
        longitud = n - (k - 1) * d
        bloque = w[inicio : inicio + longitud]
        bloque[:] = (bloque + bloque[::-1]) / 2
        inicio += longitud
    if inicio != len(w):
        raise ValueError("El recuento de pesos es incorrecto")
    w += correccion
    w[:n] += 9 * correccion
    pesos = np.rint(w * 1.0e12).astype(np.int64)
    return k, n, np.r_[pesos[n:], pesos[:n]]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("salida", type=Path)
    ruta = parser.parse_args().salida
    k, n, pesos = buscar()
    ruta.parent.mkdir(parents=True, exist_ok=True)
    with ruta.open("w", encoding="ascii") as f:
        print(k, n, file=f)
        for peso in pesos:
            print(peso, file=f)
    print(f"{len(pesos)} pesos enteros. Comprobar el resultado con ambos verificadores.")
