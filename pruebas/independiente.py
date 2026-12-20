"""Verificación alternativa del valor exacto. Solo usa la biblioteca estándar.

Construye las progresiones a partir de sus extremos. Prueba la cota superior
por una suma de cuadrados enteros con error acotado en el cubo de signos.
"""

import sys
from collections import defaultdict
from math import isqrt
from pathlib import Path


def progresiones(k, n):
    pares = []
    for primero in range(n):
        for ultimo in range(primero + 1, n):
            salto, resto = divmod(ultimo - primero, k - 1)
            if resto == 0:
                pares.append((salto, primero, ultimo))
    for salto, primero, ultimo in sorted(pares):
        yield tuple(range(primero, ultimo + 1, salto))


def inferior(k, n):
    if n == k * k:
        # La mitad alta de cada periodo invierte el signo de la mitad baja.
        signos = [1 - 2 * ((2 * i // (k + 1)) % 2) for i in range(n - 1)]
    else:
        # La columna inicial alterna, las otras k-1 son constantes y suman cero.
        media = (k - 1) // 2
        fila = [1] * media + [-1] * media
        signos = ([1] + fila + [-1] + fila) * media + [1]
    if len(signos) != n - 1:
        raise ValueError("Longitud del ejemplo incorrecta")
    sumas = [sum(signos[x] for x in ap) for ap in progresiones(k, n - 1)]
    if not sumas or max(map(abs, sumas)) != 1:
        raise ValueError("Falla la construcción inferior")
    print(f"{n - 1} posiciones, {len(sumas)} sumas en {{-1,1}}", flush=True)


def matriz(fichero):
    with open(fichero, encoding="ascii") as f:
        k, n = map(int, f.readline().split())
        if k < 3 or k % 2 != 1 or n not in (k * (k - 1) + 2, k * k):
            raise ValueError("Se requiere k impar y n igual a k(k-1)+2 o k²")
        inferior(k, n)
        matriz = [[0] * n for _ in range(n)]
        total = 0

        def sumar(peso, vector):
            nonlocal total
            total += peso
            # Matriz completa. Se tratan las entradas repetidas por suma.
            for i, a in vector:
                fila, factor = matriz[i], a * peso
                for j, b in vector:
                    fila[j] += factor * b

        lista = list(progresiones(k, n))
        ultimo_paso = (n - 1) // (k - 1)
        if len(lista) != sum(n - d * (k - 1) for d in range(1, ultimo_paso + 1)):
            raise ValueError("Recuento de progresiones incorrecto")
        for ap in lista:
            sumar(int(next(f)), [(i, 1) for i in ap])
        for i in range(n):
            sumar(int(next(f)), [(i, 1)])
        for linea in f:
            datos = [int(x) for x in linea.split()]
            if len(datos) % 2 != 1 or datos[0] >= 0:
                raise ValueError("Línea adicional inválida")
            vector = defaultdict(int)
            for i in range(1, len(datos), 2):
                if not 0 <= datos[i] < n:
                    raise ValueError("Posición inválida")
                vector[datos[i]] += datos[i + 1]
            if sum(vector.values()) % 2 == 0:
                raise ValueError("No queda garantizada una forma impar")
            sumar(datos[0], list(vector.items()))
    if total >= 0:
        raise ValueError("No se obtiene cota superior negativa")
    return matriz, total, k


def descomponer(matriz, total, orden):
    # Si Q = L Lᵀ + E, entonces xᵀQx ≥ -∑|Eᵢⱼ| para todo vector de signos.
    # Se usa isqrt únicamente para elegir los enteros de L.
    n = len(matriz)
    Q = matriz
    for k in range(n):
        pivote = isqrt(Q[k][k])
        if not pivote:
            raise ValueError("No se ha podido generar el siguiente cuadrado")
        v = (
            [0] * k
            + [pivote]
            + [(Q[i][k] + pivote // 2) // pivote for i in range(k + 1, n)]
        )
        # Se resta el producto exterior en las dos mitades, conservando el error.
        for i in range(k, n):
            fila, factor = Q[i], v[i]
            for j in range(k, n):
                fila[j] -= factor * v[j]
    error = sum(sum(map(abs, fila)) for fila in Q)
    margen = -total - error
    if margen <= 0:
        raise ValueError("La suma de los errores no permite decidir")
    print(
        f"{n} posiciones, suma de pesos {total}, "
        f"error total {error}, margen positivo {margen}"
    )
    print(f"N({orden},2) = {n}")


if __name__ == "__main__":
    raiz = Path(__file__).resolve().parents[1] / "resultados"
    rutas = sys.argv[1:] or [
        *(raiz / f"cota{k}paridad.txt" for k in (11, 13, 17, 19, 23, 29)),
        raiz / "cota31.txt",
    ]
    for ruta in rutas:
        descomponer(*matriz(ruta))
