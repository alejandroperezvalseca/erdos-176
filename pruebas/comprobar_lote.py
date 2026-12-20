"""Revisa la cobertura del registro. Con un directorio comprueba los DRAT guardados."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
from subprocess import run, PIPE
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from computo.certificar import lotes, problema


def verificar(filas, pruebas=None):
    con_pruebas = pruebas is not None
    esperado = list(lotes(19, 6))
    if len(esperado) != 4816:
        raise ValueError('Número de casos incorrecto')
    with TemporaryDirectory() as ruta:
        cnf = Path(ruta)/'instancia.cnf'
        drat = Path(ruta)/'instancia.drat'
        for fila, (C, c) in zip(filas, esperado, strict=True):
            cols = [i+1 for i in C]
            if ((fila['p'], fila['columnas'], fila['c']) != (19, cols, c)
                    or fila['verificado'] is not True):
                raise ValueError(('Registro inesperado', fila))
            if not con_pruebas:
                continue
            nombre = '19-' + '-'.join(map(str,cols)) + f'-c{c}.drat.gz'
            drat.write_bytes(gzip.decompress((pruebas/nombre).read_bytes()))
            formula = problema(19, C, c)
            formula.to_file(str(cnf))
            if (fila['cnf_sha256'] != hashlib.sha256(cnf.read_bytes()).hexdigest()
                    or fila['clausulas'] != len(formula.clauses)
                    or fila['bytes_drat'] != drat.stat().st_size):
                raise ValueError(('Metadatos incompatibles', nombre))
            b = run([ROOT/'.tools/drat-trim/drat-trim', cnf, drat], stdout=PIPE, stderr=PIPE)
            if b.returncode or b's VERIFIED' not in b.stdout:
                raise ValueError((nombre, b.stdout[-400:], b.stderr[-200:]))
    print(len(esperado), 'casos cubiertos por el registro')
    if con_pruebas:
        print('Todos los DRAT aceptados por drat-trim')
    else:
        print('Solo se ha comprobado el registro. Para verificar pruebas usa --pruebas.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--registro', type=Path, default=ROOT/'resultados/seis.jsonl')
    parser.add_argument('--pruebas', type=Path)
    opt = parser.parse_args()
    with opt.registro.open() as f:
        verificar(map(json.loads, f), opt.pruebas)
