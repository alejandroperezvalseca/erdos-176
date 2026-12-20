"""Generate and independently check DRAT proofs for restricted instances of problem 176."""
import argparse
from itertools import combinations
from pathlib import Path
from subprocess import run, PIPE
from tempfile import TemporaryDirectory
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import CNF
import hashlib, json, gzip
from pysat.solvers import Solver
from functools import lru_cache

@lru_cache(maxsize=None)
def pasos(p):
    n=p*(p-1)+2
    salida=[]
    for d in range(1,p):
        for a in range(1,n-(p-1)*d+1):
            t=[0]*p
            for i in range(a,a+p*d,d):t[(i-1)%p]=i
            assert all(t)
            salida.append(t)
    return salida

def problema(p,C,c):
    """Un signo por lugar libre. C usa índices de columna desde cero."""
    n=p*(p-1)+2
    sat=CNF()
    top=n
    for a in (1,2):
        for s in (1,-1):
            f=CardEnc.atmost([s*i for i in range(a,n+1,p)],bound=(p+1)//2,top_id=top)
            top=f.nv
            sat.extend(f)
    if c==0:sat.append([1])
    for s in (1,-1):
        ancho=(len(C)+1-s*c)//2+1
        if ancho>len(C):continue
        for indices in combinations(C,ancho):
            vistos=set()
            for t in pasos(p):
                lits=tuple(-s*t[r] for r in indices)
                if lits not in vistos:
                    sat.append(lits)
                    vistos.add(lits)
    return sat

def simetria(p,C):
    return tuple(sorted((1-x)%p for x in C))

def lotes(p,r):
    assert 2<=r<=p and p%2==1 and all(p%d for d in range(2,p))
    for cola in combinations(range(2,p),r-2):
        C=(0,1)+cola
        if C>simetria(p,C):continue
        for c in range((p-r)%2,min(p-r,r+1)+1,2):
            yield C,c

def certificar(p,C,c,ruta,pruebas):
    f=problema(p,C,c)
    cnf,drat=(ruta/f'p{p}.{ext}' for ext in ['cnf','drat'])
    f.to_file(str(cnf))
    with Solver(name='glucose42',with_proof=True,bootstrap_with=f.clauses) as motor:
        if motor.solve():
            raise ValueError(('SAT',p,C,c,motor.get_model()))
        drat.write_text('\n'.join(motor.get_proof())+'\n')
    b=run(['.tools/drat-trim/drat-trim',cnf,drat],stdout=PIPE,stderr=PIPE)
    if b.returncode or b's VERIFIED' not in b.stdout:
        raise ValueError((p,C,c,b.stdout[-400:],b.stderr[-200:]))
    if pruebas:
        nombre=f'{p}-'+'-'.join(str(r+1) for r in C)+f'-c{c}.drat.gz'
        (pruebas/nombre).write_bytes(gzip.compress(drat.read_bytes(),compresslevel=2,mtime=0))
    return dict(p=p,columnas=[x+1 for x in C],c=c,clausulas=len(f.clauses),
                cnf_sha256=hashlib.sha256(cnf.read_bytes()).hexdigest(),
                bytes_drat=drat.stat().st_size,verificado=True)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('p',type=int)
    parser.add_argument('r',type=int)
    parser.add_argument('--inicio',type=int,default=0)
    parser.add_argument('--fin',type=int,default=None)
    parser.add_argument('--salida',type=Path,required=True)
    parser.add_argument('--pruebas',type=Path)
    arg=parser.parse_args()
    if arg.pruebas:arg.pruebas.mkdir(parents=True,exist_ok=True)
    inicio=monotonic()
    trabajos=list(lotes(arg.p,arg.r))[arg.inicio:arg.fin]
    with TemporaryDirectory() as d,arg.salida.open('w') as f:
        for i,(C,c) in enumerate(trabajos):
            fila=certificar(arg.p,C,c,Path(d),arg.pruebas)
            print(json.dumps(fila,separators=(',',':')),file=f,flush=True)
            if (i+1)%100==0 or i<4:
                print(i+1,len(trabajos),round(monotonic()-inicio,1),fila['clausulas'],fila['bytes_drat'],flush=True)
    print('Total',len(trabajos),round(monotonic()-inicio,1))
if __name__=='__main__':main()
