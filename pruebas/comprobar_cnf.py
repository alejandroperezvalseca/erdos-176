"""Cross-check the compressed instances against literal arithmetic progressions."""
from itertools import combinations, product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from computo.certificar import lotes, problema, simetria
from verificar176 import progresiones
from pysat.solvers import Solver


def completas(p,r):
    n = p*(p-1)+2
    for C,c in lotes(p,r):
        fijo = [i for i in range(p) if i not in C]
        signos = {x:(1 if i < (len(fijo)+c)//2 else -1) for i,x in enumerate(fijo)}
        with Solver(name='cadical195',bootstrap_with=problema(p,C,c).clauses) as sat:
            xs = [i for i in range(1,n+1) if (i-1)%p in C]
            for v in product((-1,1), repeat=len(xs)):
                if not c and v[0]<0:
                    continue
                f = {i:s for i,s in zip(xs,v)}
                for i in range(1,n+1):
                    if i not in f:
                        f[i] = signos[(i-1)%p]
                esperado = all(abs(sum(f[i] for i in ap))==1 for ap in progresiones(p,n))
                assert sat.solve(assumptions=[x*s for x,s in zip(xs,v)])==esperado,(p,C,c,v)


def cobertura(p,r):
    vistos = set(lotes(p,r))
    todos = 0
    for otros in combinations(range(2,p),r-2):
        C = (0,1)+otros
        reflejada = simetria(p,C)
        # Reversing the interval n,...,1 induces this permutation.
        n = p*(p-1)+2
        assert {((n+1-i)-1)%p for i in range(1,n+1) if (i-1)%p in C}==set(reflejada)
        for c in range(-(p-r),p-r+1,2):
            todos+=1
            if abs(c)>r+1:
                assert min(abs(c+b) for b in range(-r,r+1,2))>1
            else:
                assert (C,abs(c)) in vistos or (reflejada,abs(c)) in vistos
    print(p,r,todos,'casos antes de las simetrías,',len(vistos),'tras la reducción')


if __name__=='__main__':
    for p,r in [(3,2),(3,3),(5,2),(5,3)]:
        completas(p,r)
        cobertura(p,r)
    cobertura(19,6)
