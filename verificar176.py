"""Erdős #176. Comprueba el ejemplo y busca excepciones con ≤4 columnas variables."""
from itertools import combinations, product
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


def progresiones(p, n):
    for d in range(1, (n-1)//(p-1)+1):
        for a in range(1, n-(p-1)*d+1):
            yield range(a, a+p*d, d)


def ejemplo(p):
    # La columna 1 alterna. Las otras p-1 columnas suman cero.
    n = p*(p-1)+1
    def signo(x):
        fila, columna = divmod(x-1, p)
        return (-1)**(fila if columna == 0 else columna)
    sums = [abs(sum(map(signo, ap))) for ap in progresiones(p, n)]
    assert set(sums) == {1}
    print(f'{n} posiciones, {len(sums)} progresiones, máximo {max(sums)}', flush=True)


def grupos(p, columnas, directo):
    n = p*(p-1)+2
    if directo:
        return {tuple(sorted(x for x in ap if (x-1)%p+1 in columnas))
                for ap in progresiones(p, n) if ap.step < p}
    # Mismo conjunto por congruencias en cada progresión.
    return {tuple(sorted(a+d*((r-a)*pow(d,-1,p)%p) for r in columnas))
            for d in range(1,p) for a in range(1,n-(p-1)*d+1)}


def viable(p, grupos_ap, c, solver):
    n = p*(p-1)+2
    top = n
    directo = solver == 'cadical195'
    with Solver(name=solver) as sat:
        for r in (1, 2):
            for signo in (1, -1):
                enc = CardEnc.atmost([signo*x for x in range(r,n+1,p)],
                                     bound=(p+1)//2, top_id=top,
                                     encoding=EncType.seqcounter if directo else EncType.totalizer)
                sat.append_formula(enc.clauses)
                top = enc.nv
        for g in grupos_ap:
            if directo:
                # Si hay t signos del tipo elegido, su suma orientada es 2t-len(g).
                for signo in (1, -1):
                    limite = (len(g)+1-signo*c)//2
                    for sub in combinations(g, limite+1):
                        sat.add_clause([-signo*x for x in sub])
            else:
                for signos in product((-1,1), repeat=len(g)):
                    if abs(c+sum(signos)) > 1:
                        sat.add_clause([-s*x for s,x in zip(signos,g)])
        return sat.solve()


def barrido(p):
    total = 0
    for i,j in combinations(range(3,p+1),2):
        columnas = (1,2,i,j)
        g = grupos(p,columnas,True)
        assert g == grupos(p,columnas,False) and all(len(t)==4 for t in g)
        for c in range(1,min(5,p-4)+1,2):
            resultados = [viable(p,g,c,s) for s in ('cadical195','glucose42')]
            assert resultados == [False,False], (columnas,c,resultados)
            total += 1
    print(f'p={p}, {total} casos descartados por ambos motores',flush=True)


if __name__ == '__main__':
    ejemplo(19)
    # Control positivo en p=7, con las siete columnas libres y suma fija cero.
    prueba = grupos(7,range(1,8),True)
    for motor in ('cadical195','glucose42'):
        assert viable(7,prueba,0,motor)
    print('Control positivo superado para p=7',flush=True)
    barrido(19)
