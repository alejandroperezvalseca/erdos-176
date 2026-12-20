"""Contraste de la cota cuadrática sin bibliotecas externas. Para k moderado."""

import argparse
from certificado_entero import definidos_positivos


def datos(k):
    if k < 3 or k % 2 == 0:
        raise ValueError("Se necesita un k impar desde 3")
    n = k * k
    # Parámetros (tope, suplemento, desplazamiento, peso del último paso)
    ajustes = {3: (5, 3, 0, 2), 5: (10, 3, 0, 2), 7: (18, 13, 1, 4), 9: (10, 7, 1, 4)}
    tope, extra, origen, final = ajustes.get(k, (k - 1, k, 0, k - 3))
    if k >= 185:
        tope, extra, final = k - 2, k + (k - 1) // 2, k - 3 + (k - 7) // 2
    diagonal = [min(i + 1 + origen, n - i + origen, tope) for i in range(n)]
    for i in range(0, n, (k + 1) // 2):
        diagonal[i] += extra
    normal = 2
    if k < 11:
        escala = sum(diagonal)
        diagonal = [x * (k**3 + k + final) for x in diagonal]
        normal *= escala
        final *= escala
    return diagonal, normal, final


def matriz(k):
    # Enumerar progresiones completas por extremos. Guardar la parte superior.
    diagonal, normal, final = datos(k)
    n = len(diagonal)
    b = [[0] * n for _ in range(n)]
    masa = -sum(diagonal)
    for i in range(n):
        b[i][i] = -diagonal[i]
    for a in range(n):
        for z in range(a + k - 1, n, k - 1):
            d = (z - a) // (k - 1)
            w = final if d == k + 1 else normal
            masa += w
            for i in range(a, z + 1, d):
                fila = b[i]
                for j in range(i, z + 1, d):
                    fila[j] += w
    if masa != -(k >= 11) or min(normal, final) <= 0:
        raise ValueError("Pesos incompatibles")
    return b


def comprobar(k):
    b = matriz(k)
    # Se puede multiplicar Q por cualquier entero positivo para reducir el
    # efecto del redondeo hacia abajo en los complementos de Schur.
    for i, fila in enumerate(b):
        for j in range(i, len(b)):
            fila[j] *= 32
    pivotes = definidos_positivos(b)
    print(f"k={k}, {len(pivotes)} pivotes positivos, mínimo {min(pivotes)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("longitud", type=int, nargs="*", default=[3, 5, 7, 9, 11, 13, 15])
    for k in parser.parse_args().longitud:
        comprobar(k)
