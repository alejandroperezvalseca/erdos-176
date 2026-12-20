"""Verifica una combinación de cuadrados de formas lineales de suma impar."""
from pathlib import Path
import sys
from certificado_entero import definidos_positivos


def prueba(path):
    datos = iter(Path(path).read_text().splitlines())
    k, n = map(int,next(datos).split())
    if not (3 <= k <= n and k%2):
        raise ValueError('k debe ser impar')
    B = [[0]*n for _ in range(n)]
    s = 0
    def agregar(c,coefs):
        nonlocal s
        s += c
        for i,u in coefs.items():
            for j,v in coefs.items():
                if i<=j:
                    B[i][j] += c*u*v
    base = 0
    for d in range(1,(n-1)//(k-1)+1):
        for a in range(n-(k-1)*d):
            agregar(int(next(datos)),dict.fromkeys(range(a,a+k*d,d),1))
            base+=1
    for a in range(n):
        agregar(int(next(datos)),{a:1})
    extras=0
    for line in datos:
        w,*pairs=map(int,line.split())
        if w>=0 or len(pairs)%2:
            raise ValueError('Peso o número de entradas incorrecto')
        vs=dict(zip(pairs[::2],pairs[1::2]))
        if len(vs)*2!=len(pairs) or any(t<0 or t>=n for t in vs) or sum(vs.values())%2!=1:
            raise ValueError('La forma adicional debe ser impar y estar definida en el intervalo')
        agregar(w,vs)
        extras+=1
    if s>=0:
        raise ValueError('Insuficiente margen en la combinación de cuadrados')
    pivotes=definidos_positivos(B)
    print(f'k={k}, N={n}, {base} progresiones, {extras} formas impares, '
          f'suma {s}, {n} pivotes positivos, mínimo {min(pivotes)}')
    return k,n


if __name__=='__main__':
    prueba(sys.argv[1] if len(sys.argv)>1 else
           Path(__file__).resolve().parents[1]/'resultados'/'cota19paridad.txt')
