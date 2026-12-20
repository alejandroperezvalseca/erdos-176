"""Verificador exacto de la cota finita. No requiere dependencias externas."""
from pathlib import Path
import sys


def verificar(fichero):
    nums = list(map(int, Path(fichero).read_text().split()))
    k, n = nums[:2]
    if k < 3 or k%2 == 0 or n < k:
        raise ValueError('Se requiere una longitud impar de al menos tres')
    pesos = nums[2:]
    if sum(pesos) >= 0:
        raise ValueError('La suma de los pesos debe ser negativa')
    # Matriz de la forma cuadrática, almacenada por su mitad superior.
    B = [[0]*n for _ in range(n)]
    pos = 0
    for d in range(1,(n-1)//(k-1)+1):
        for a in range(n-(k-1)*d):
            w = pesos[pos]
            pos += 1
            for i in range(a,a+k*d,d):
                for j in range(i,a+k*d,d):
                    B[i][j] += w
    if len(pesos) != pos+n:
        raise ValueError('Número de pesos incorrecto')
    for i, w in enumerate(pesos[pos:]):
        B[i][i] += w
    pivotes = definidos_positivos(B)
    print(f'k={k}, N={n}, {pos} progresiones, suma de pesos {sum(pesos)}, '
          f'{len(pivotes)} pivotes positivos, mínimo {min(pivotes)}')


def definidos_positivos(B):
    n = len(B)
    for i, fila in enumerate(B):
        for j in range(i,n):
            fila[j] *= n*n
    # Si el complemento de Schur redondeado hacia abajo es definido positivo,
    # también lo es el real. El ajuste diagonal domina el error de redondeo.
    pivotes = []
    for t in range(n):
        fila = B[t]
        pivote = fila[t]
        if pivote <= 0:
            raise ValueError(f'Pivote no positivo en {t}')
        pivotes.append(pivote)
        m = n-t-1
        for i in range(t+1,n):
            u = fila[i]
            nueva = B[i]
            for j in range(i,n):
                nueva[j] -= (u*fila[j])//pivote
            nueva[i] -= m
    return pivotes


if __name__ == '__main__':
    verificar(sys.argv[1] if len(sys.argv)>1 else
              Path(__file__).resolve().parents[1]/'resultados'/'cota19.txt')
