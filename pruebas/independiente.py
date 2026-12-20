"""Verificación alternativa del valor exacto. Solo usa la biblioteca estándar.

Construye las progresiones a partir de sus extremos. Prueba la cota superior
por una suma de cuadrados enteros con error acotado en el cubo de signos.
"""

import sys
from collections import defaultdict
from math import isqrt
from pathlib import Path


def progresiones(n):
    pares = []
    for primero in range(n):
        for ultimo in range(primero + 1, n):
            salto, resto = divmod(ultimo - primero, 18)
            if resto == 0:
                pares.append((salto, primero, ultimo))
    for salto, primero, ultimo in sorted(pares):
        yield tuple(range(primero, ultimo + 1, salto))


def inferior():
    # Desde cero, 19 términos en la primera columna y 18 en cada una de las otras.
    signos = ([1] + [1] * 9 + [-1] * 9 + [-1] + [1] * 9 + [-1] * 9) * 9 + [1]
    if len(signos) != 343:
        raise ValueError("Longitud del ejemplo incorrecta")
    sumas = [sum(signos[x] for x in ap) for ap in progresiones(343)]
    if len(sumas) != 3097 or max(map(abs, sumas)) != 1:
        raise ValueError("Falla la construcción inferior")
    print(f"343 posiciones, {len(sumas)} sumas en {{-1,1}}")


def matriz(fichero):
    with open(fichero, encoding="ascii") as f:
        if f.readline().split() != ["19", "344"]:
            raise ValueError("Se requiere el caso de longitud 344 y orden 19")
        n = 344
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

        lista = list(progresiones(344))
        if len(lista) != 3116:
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
    return matriz, total


def descomponer(matriz, total):
    # Si Q = L Lᵀ + E, entonces xᵀQx ≥ -∑|Eᵢⱼ| para todo vector de signos.
    # Se usa isqrt únicamente para elegir los enteros de L.
    n = len(matriz)
    escala = 1
    Q = [[x * escala**2 for x in fila] for fila in matriz]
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
    margen = -total * escala**2 - error
    if margen <= 0:
        raise ValueError("La suma de los errores no permite decidir")
    print(
        f"344 posiciones, suma de pesos {total}, factor {escala**2}, "
        f"error total {error}, margen positivo {margen}"
    )
    print("N(19,2) = 344")


if __name__ == "__main__":
    inferior()
    ruta = Path(__file__).resolve().parents[1] / "resultados" / "cota19paridad.txt"
    descomponer(*matriz(sys.argv[1] if len(sys.argv) > 1 else ruta))
