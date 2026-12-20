# Un contraejemplo a la fórmula para primos en el problema 176

El [mensaje 8414 del foro de Erdős Problems](https://www.erdosproblems.com/forum/thread/176#post-8414) sugiere que $N(p,2)=p(p-1)+2$ para todo primo $p\ge11$. **El primo 31 refuta esa fórmula.** La predicción da 932, pero hay una sucesión de 960 signos que evita el umbral. Esta es una conjetura sobre valores exactos, más específica que las preguntas originales de [Erdős y Graham](https://www.erdosproblems.com/176).

La [construcción por bloques](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/blob/v1.0.0/lean/Erdos176/Stripes.lean) y la [cota inferior para toda la familia](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/blob/v1.0.0/lean/Erdos176/Threshold.lean) aparecen en [*Quadratic Bounds for Fixed-Length Arithmetic Progression Discrepancy*, v1.0.0](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/tree/v1.0.0), publicado el 12 de diciembre de 2026. Allí se formalizan en Lean como `stripe_balance`, `mersenne_witness` y `mersenne_lower`. Usamos ese resultado para refutar la fórmula del foro en 31.

## Demostración

Para $m\ge2$ pongamos $q=2^m$ y $k=q-1$. Entonces

```math
\boxed{N(k,2)\ge k^2.}
```

Definimos una sucesión de periodo $q$ mediante un bloque de $q/2$ signos positivos y otro de $q/2$ negativos. Usamos sus primeros $k^2-1=(k-1)q$ términos. En cualquier progresión de $k$ posiciones dentro de ese intervalo el paso $d$ cumple

```math
1+(k-1)d\le(k-1)q,\qquad 1\le d < q.
```

Basta mostrar que en la sucesión periódica infinita la suma de **$q$ términos** de paso $d$ siempre es cero. Escribamos $d=2^s u$ con $u$ impar y $s<m$. Dividimos los $q$ términos en $2^s$ bloques de $2^{m-s}$ términos. En cada bloque emparejamos su primera mitad con la segunda. Las posiciones emparejadas difieren en

```math
2^{m-s-1}d=2^{m-1}u\equiv q/2\pmod q,
```

por lo que llevan signos opuestos. La suma de los primeros $q-1$ términos es el opuesto del término restante, luego vale $1$ o $-1$. El término auxiliar puede caer fuera del intervalo porque la sucesión periódica está definida en todos los enteros positivos.

En el caso $q=32$ basta repetir treinta veces 16 signos positivos y 16 negativos. El número 31 es primo, pues ninguno de 2, 3 y 5 lo divide. Así

```math
N(31,2)\ge 961>932=31\cdot30+2.
```

La construcción funciona para toda longitud $2^m-1$, sea prima o compuesta. En particular, explica también la obstrucción en $3$ y $7$ y se aplica a cualquier primo de Mersenne $p\ge11$. No hace falta suponer que existan infinitos primos de Mersenne.

## Antecedentes y alcance

En los [datos de T. Alexander Lystad](https://zenodo.org/records/21840279), los archivos de ejemplos para $(k,N)=(3,8),(7,48),(15,224)$ ya presentan el patrón de dos mitades opuestas, salvo un cambio global de signo. Se comprobó directamente en `code/witnesses/` del paquete ligero v1.3. La cota general permite aplicar el patrón a todos los primos de Mersenne de la conjetura del foro.

La [conjetura cuadrática de M. J. Goss, Jr.](https://zenodo.org/records/21430486) propone $N(k,2)\le k^2$ para todo $k\ge2$. La [demostración de la cota superior](../notes/square.md) establece la igualdad en cada longitud $2^m-1$. El certificado independiente para 961 confirma esta igualdad en 31.

## Control directo

El [programa de comprobación](../pruebas/mersenne.py) enumera todos los inicios y todos los pasos positivos. En 960 posiciones cuenta 14 880 progresiones de longitud 31, con 7440 sumas de cada signo. Puede ejecutarse desde la raíz con Python 3.10 o posterior.

~~~sh
python pruebas/mersenne.py
~~~

El paso 32 aparece por primera vez al añadir la posición 961. La progresión $1,33,\ldots,961$ es entonces monocromática en esta construcción. Para descartar todas las demás sucesiones en 961 se necesita [un argumento adicional](treintayuno.md).

## Comprobación formal de la refutación

El [archivo autónomo](../pruebas/Contraejemplo31.lean) comprueba el caso 31 solo con la biblioteca estándar de Lean 4.28.0. Define la primalidad por divisores, demuestra que ninguno de los enteros de 2 a 30 divide a 31 y para cada paso de 1 a 31 encuentra una separación de 1, 2, 4, 8 o 16 puestos que invierte el signo. Así prueba que se evita el umbral en todo intervalo de longitud a lo sumo 960. Se puede revisar con `lean pruebas/Contraejemplo31.lean`.

En [Mersenne.lean](../formal/Erdos176/Mersenne.lean), la prueba de cancelación es por inducción en el exponente. Con paso impar se emparejan directamente las dos mitades. Para un paso par se dividen el paso y el tamaño de los bloques por dos y se aplica la hipótesis a cada mitad. El teorema `mersenne_lower` prueba que para $k+1=2\cdot2^m$, $k\ge2$ y $n<k^2$ existe una sucesión que evita el umbral.

El teorema `prime_formula_false` refuta incluso la afirmación más débil de que $p(p-1)+2$ posiciones basten para todos los primos $p\ge11$. Lean comprueba que 31 es primo y que $932<961$. Ningún paso de esta refutación usa `native_decide`, los pesos de un certificado ni una búsqueda exhaustiva.
