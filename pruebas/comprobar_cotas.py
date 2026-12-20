"""Pruebas exactas de las identidades de notas/cotas.md. Solo biblioteca estándar."""
from collections import defaultdict
from itertools import combinations, product
from fractions import Fraction


def T(n):
    return n*(n+1)*(n+2)//6


def comprobar_matriz(n, k, i, j):
    # Dos formas de construir la misma matriz. La primera enumera las PA
    # directamente. La segunda expande cuadrados sobre intervalos.
    q, r = k-1, j-i
    pares = defaultdict(int)
    for x in range(1,n+1):
        pares[x,x] = x*(n+1-x)
    for d in range(1,(n-1)//q+1):
        for a in range(1,n-q*d+1):
            pares[a+i*d,a+j*d] += a*(n+1-a-q*d)
    for b in range(1,r+1):
        xs = range(b,n+1,r)
        m = len(xs)
        def F(u,v):
            if u<0 or v>=m:
                return 0
            return max(0,xs[u]-i*(v-u))*max(0,n+1-xs[v]-(q-j)*(v-u))
        # Sumamos los rectángulos por acumulación en dos direcciones.
        rect = [[0]*(m+1) for _ in range(m+1)]
        for u in range(m):
            for v in range(m-1,u-1,-1):
                c = F(u,v)-F(u-1,v)-F(u,v+1)+F(u-1,v+1)
                assert c>=0, (n,k,i,j,b,u,v,c)
                rect[u][v] = c+rect[u-1][v]+rect[u][v+1]-rect[u-1][v+1]
                assert rect[u][v]==pares.pop((xs[u],xs[v]),0)
    assert not pares


def comprobar_trapecio(n,k):
    q = k-1
    W = sum(T(t) for t in range(n-q,0,-q))
    assert 24*q*W + 12*q*T(n) >= n*n*(n+2)**2
    assert 4*q*W > (n-2*q)*T(n)
    return W


def comprobar_signos(n,k):
    q = k-1
    W = comprobar_trapecio(n,k)
    ap = [(range(a,a+k*d,d),a*(n+1-a-q*d)) for d in range(1,(n-1)//q+1)
          for a in range(1,n+1-q*d)]
    for signos in product((-1,1), repeat=n-1):
        f = (0,1)+signos
        e = sum(w*sum(f[x] for x in p)**2 for p,w in ap)
        assert e >= k*W-k*q//2*T(n)
    return 2**(n-1)


if __name__ == '__main__':
    matrices = 0
    for n in [*range(2,30),43,64,100]:
        for k in range(2,min(19,n)+1):
            for i,j in combinations(range(k),2):
                comprobar_matriz(n,k,i,j)
                matrices+=1
    print(matrices,'matrices reconstruidas con coeficientes no negativos',flush=True)
    total = sum(comprobar_signos(n,k) for n in range(2,13) for k in range(2,n+1))
    print(total,'pares de signos y longitudes comprobados, módulo inversión global',flush=True)
    for k in range(2,100):
        for b in range(k):
            if b*b>=k:
                break
            q=k-1
            N=2*q-(-(2*k*q*q)//(k-b*b))
            W=comprobar_trapecio(N,k)
            assert Fraction(W,T(N)) > Fraction(k*q,2*(k-b*b))
    print('Umbrales comprobados para k = 2 a 99')
