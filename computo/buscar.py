"""Busca certificados para longitudes primas mediante matrices y cortes de paridad.

La búsqueda es heurística. Solo los verificadores de enteros deciden si sirve el resultado.
"""

import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import argparse
import time
from pathlib import Path

import numpy as np
from scipy.optimize import minimize
from scipy.sparse import csr_matrix, eye, vstack


def model(p, n):
    r = []
    for d in range(1, (n - 1) // (p - 1) + 1):
        for a in range(n - (p - 1) * d):
            r.append(range(a, a + p * d, d))
    rows = np.fromiter((i for row in r for i in row), dtype=np.int32)
    B = csr_matrix(
        (np.ones(len(rows)), rows, np.arange(len(r) + 1) * p), shape=(len(r), n)
    )
    return B


def canonical(n, p):
    # Se penalizan configuraciones casi periódicas de periodo p+1.
    length, steps = {
        11: (3, (4, 8, 16, 20, 28, 32, 40, 44)),
        13: (7, (2, 4, 6, 8, 10, 12, 16, 18)),
        17: (3, (6, 12, 24, 30, 42, 48, 60, 66)),
        19: (5, (4, 8, 12, 16, 24, 28, 32, 36)),
        23: (3, (8, 16, 32, 40, 56, 64, 80, 88)),
        29: (3, (10, 20, 40, 50, 70, 80, 100, 110, 130, 140)),
    }[p]
    rows = []
    for d in steps:
        for i in range(n - (length - 1) * d):
            row = np.zeros(n)
            row[i : i + length * d : d] = 1
            rows.append(row)
    return csr_matrix(np.array(rows))


def gram_pairs(Y, threshold):
    """Calcula correlaciones por bloques para limitar el uso de memoria."""
    n = Y.shape[0]
    if n < 8000:
        G = (Y @ Y.T).astype(np.float32)
        i, j = np.where(np.triu(abs(G) > threshold, 1))
        return G, i, j
    G = np.empty((n, n), dtype=np.float32)
    pairs = []
    for start in range(0, n, 256):
        block = G[start : start + 256]
        block[:] = Y[start : start + 256] @ Y.T
        i, j = np.where(np.triu(abs(block) > threshold, 1 + start))
        pairs.append((i + start, j))
    i, j = (np.concatenate(seq) for seq in zip(*pairs))
    return G, i, j


def newcuts(Y, count, threshold, rng):
    # Se buscan ternas firmadas de vectores casi unitarios con suma de norma < 1.
    # Primero se elige una pareja correlacionada y luego el mejor tercer vector.
    G, i, j = gram_pairs(Y, threshold)
    if not len(i):
        return
    if len(i) > 128000:
        select = rng.choice(len(i), 128000, replace=False)
        i, j = i[select], j[select]
    candidates = []
    for a in range(0, len(i), 48):
        u, v = i[a : a + 48], j[a : a + 48]
        z = np.where(G[u, v] > 0, -1.0, 1.0).astype(np.float32)
        w = G[u, :] + z[:, None] * G[v, :]
        h = abs(w)
        ind = np.arange(len(u))
        h[ind, u] = 0.0
        h[ind, v] = 0.0
        k = np.argmax(h, axis=1)
        cost = 1 + G[u, v] * z - h[ind, k]
        s = -np.sign(w[ind, k])
        candidates.append(np.stack([cost, u + 1, z * (v + 1), s * (k + 1)], axis=1))
    coord = np.vstack(candidates)
    coord = coord[coord[:, 0] < -0.001]
    if len(coord) > 5 * count:
        coord = coord[np.argpartition(coord[:, 0], 5 * count)[: 5 * count]]
    for val, u, v, w in coord[coord[:, 0].argsort()]:
        key = tuple(sorted([int(u), int(v), int(w)], key=abs))
        if key[0] < 0:
            key = tuple(-x for x in key)
        yield val, key


def opt(path, p=19, rounds=None, threshold=64, seed=42):
    n = p * (p - 1) + 2
    rank, limit, default_rounds, cap, tol = {
        11: (36, 300, 5, 1250, 0.06),
        13: (44, 340, 7, 1900, 0.05),
        17: (52, 340, 5, 3100, 0.07),
        19: (56, 410, 15, 3600, 0.045),
        23: (64, 360, 7, 4800, 0.075),
        29: (72, 350, 10, 6800, 0.12),
    }[p]
    if rounds is None:
        rounds = default_rounds
    if rounds < 1:
        raise ValueError("Se necesita al menos una etapa")
    path.parent.mkdir(parents=True, exist_ok=True)
    P = vstack([eye(n), model(p, n)], format="csr")
    L = P.shape[0]
    E = canonical(n, p)
    B0 = vstack([P, E], format="csr")
    K = B0.shape[0]
    B0t = B0.T.tocsr()
    rng = np.random.default_rng(seed)
    X = rng.standard_normal((n, rank))
    X /= np.linalg.norm(X, axis=1)[:, None]
    start = time.time()
    keys = {}
    for it in range(rounds):
        m = len(keys)
        if keys:
            seq = np.array(list(keys)).ravel()
            U = csr_matrix(
                (np.sign(seq), abs(seq) - 1, np.arange(m + 1) * 3), shape=(m, L)
            )
            Ut = U.T.tocsr()
            B = vstack([B0, U @ P], format="csr")
        else:
            B = B0
            U = Ut = None
        B.sum_duplicates()
        B.eliminate_zeros()
        B.sort_indices()
        Bt = B.T.tocsr()
        A = (P.T @ P).toarray()
        A += np.eye(n) * 4
        if keys:
            A += (B[-m:, :].T @ B[-m:, :]).toarray() * 0.22
        val, U1 = np.linalg.eigh(A)
        Z0 = np.sqrt(val)[:, None] * (U1.T @ X)
        root = U1 / np.sqrt(val)[None, :]

        def res(X, m=m, U=U):
            # Cada fila extra es combinación firmada de tres filas de P.
            Y0 = B0 @ X
            Y = np.vstack([Y0, U @ Y0[:L]]) if m else Y0
            ra = np.einsum("ij,ij->i", Y, Y) - 1
            # Igualdad para posiciones y progresiones, desigualdad para las formas impares.
            ra[L:] = np.minimum(ra[L:], 0.0)
            return Y, ra

        def objective(x, root=root, m=m, Ut=Ut, res=res):
            X = root @ x.reshape(n, -1)
            Y, ra = res(X)
            Y *= 4 * ra[:, None]
            if m:
                Y[:L] += Ut @ Y[K:]
            g = (root.T @ (B0t @ Y[:K])).ravel()
            return np.dot(ra, ra), g

        r = minimize(
            objective,
            Z0.ravel(),
            method="L-BFGS-B",
            jac=True,
            options={"maxiter": limit, "maxcor": 8, "ftol": 1.0e-14, "gtol": 1.0e-7},
        )
        X = root @ r.x.reshape(n, -1)
        Y, ra = res(X)
        H = Bt @ B.multiply(ra[:, None])
        vals, V = np.linalg.eigh(H.toarray())
        margin = vals[0] - ra.sum() / n
        bestname = path
        np.savez(
            bestname,
            X=X,
            ra=ra,
            Bi=B.indices,
            Bp=B.indptr,
            Bd=B.data,
            keys=np.array(list(keys), dtype=np.int32),
        )
        print(
            n,
            X.shape[1],
            it,
            len(ra),
            r.nit,
            round(time.time() - start, 1),
            "obj",
            round(r.fun, 9),
            "min",
            round(vals[0], 8),
            "margin",
            round(margin, 8),
            flush=True,
        )
        if margin > 0.0000005:
            break
        if it == rounds - 1:
            break
        if (
            it >= 2
            and vals[0] < -0.0001
            and X.shape[1] < 85
            and r.fun > 0.012
            and it % 5 == 2
        ):
            X = np.column_stack([X, V[:, :8] * 0.004])
        if r.fun > tol and it > 0:
            limit = min(limit * 3, 6500)
            continue
        scores = newcuts(Y[:L, :], cap, threshold / 100.0, rng)
        if keys:
            norms = np.einsum("ij,ij->i", Y[-m:, :], Y[-m:, :])
            keys = {key: 0 for key, score in zip(keys, norms) if score < 1.005}
        added = 0
        for cost, key in scores:
            if key in keys:
                continue
            if not added:
                best = cost
            keys[key] = 0
            added += 1
            if added == cap:
                break
        if not added:
            if r.fun < 1.0e-7:
                break
            limit = 3500
            continue
        print(
            "cuts", round(float(best), 4), "active", len(keys), "new", added, flush=True
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("salida", type=Path)
    parser.add_argument("--k", type=int, choices=(11, 13, 17, 19, 23, 29), default=19)
    parser.add_argument("--etapas", type=int)
    parser.add_argument("--semilla", type=int, default=42)
    args = parser.parse_args()
    opt(args.salida, p=args.k, rounds=args.etapas, seed=args.semilla)
