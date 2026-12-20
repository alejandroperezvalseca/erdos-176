# Descarte de seis columnas variables para 19

En el intervalo $[1,344]$ agrupamos las posiciones por su clase módulo 19. Las columnas 1 y 2 contienen 19 posiciones cada una y deben ser no constantes, pues son progresiones de paso 19. Las demás tienen 18. Cualquier coloración en la que varíen a lo sumo seis columnas está cubierta por un conjunto $C$ de seis columnas libres que contiene las dos primeras. Se permite que algunas de las seis sean constantes.

Los pasos de 1 a 18 visitan cada columna exactamente una vez por progresión. La contribución total $c$ de las 13 columnas fijas es un entero impar. Un cambio global de signo permite tomarlo positivo. Si $c>7$, seis signos libres no pueden reducir el resultado hasta 1. Quedan $1,3,5,7$.

La reflexión $i\mapsto345-i$ permuta las columnas mediante $x\mapsto1-x\pmod {19}$ si se numeran desde cero. Hay $\binom{17}{4}=2380$ elecciones, de las que 28 son invariantes por reflexión. Quedan $(2380+28)/2=1204$ representantes y 4816 instancias al considerar las cuatro sumas. Los pasos de 20 en adelante no caben.

Para las dos columnas largas, la codificación limita a diez los signos de cada tipo. En las otras progresiones, si $`s\in\{-1,1\}`$ y $m_s$ es el número de signos de tipo $s$ en las seis posiciones libres, se necesita

```math
s c+2m_s-6\le1.
```

Basta prohibir cada conjunto de $\lfloor(7-sc)/2\rfloor+1$ posiciones de signo $s$, eliminando cláusulas duplicadas. El [generador](../computo/certificar.py) usa esta codificación. Glucose produjo pruebas DRAT de insatisfacibilidad y drat-trim aceptó las 4816. Por tanto **una coloración válida de longitud 344 tendría que variar en al menos siete columnas**. Este cálculo parcial precede al [certificado para 344](certificado.md), que cubre todas las coloraciones sin limitar el número de columnas variables.

## Reproducción

El [registro versionado](../resultados/seis.jsonl) enumera los casos, el hash de cada CNF, el tamaño del DRAT y el resultado del verificador. El registro por sí solo no demuestra insatisfacibilidad. Los ficheros DRAT comprimidos se guardan localmente en `tmp/6pruebas` y se pueden regenerar. Desde la raíz, en una copia limpia con uv, git y gcc, ejecutar

```sh
uv venv
uv pip install python-sat==1.9.dev27
git clone https://github.com/marijnheule/drat-trim.git .tools/drat-trim
git -C .tools/drat-trim checkout 2e3b2dc0ecf938addbd779d42877b6ed69d9a985
gcc -O2 -std=gnu99 .tools/drat-trim/drat-trim.c -o .tools/drat-trim/drat-trim
mkdir -p tmp
.venv/bin/python pruebas/comprobar_cnf.py
.venv/bin/python pruebas/comprobar_lote.py
.venv/bin/python computo/certificar.py 19 6 --salida tmp/seis.jsonl --pruebas tmp/6pruebas
```

El último comando ya comprueba cada prueba. Para volver a comprobar únicamente las pruebas existentes, ejecutar

```sh
.venv/bin/python pruebas/comprobar_lote.py --registro tmp/seis.jsonl --pruebas tmp/6pruebas
```

Las pruebas verifican las fórmulas generadas. La reducción a esas fórmulas depende del argumento anterior. El programa de control contrasta instancias pequeñas con todas sus coloraciones directas y revisa la cobertura por simetrías para 19.
