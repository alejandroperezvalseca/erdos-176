# Cómo se obtuvo el certificado de 344

El [resultado exacto](certificado.md) se comprueba sin ejecutar esta búsqueda. Esta nota describe la parte experimental para que sea posible reproducir el hallazgo o probar el método en otros intervalos.

## Proponer las formas impares

Sea $P$ la matriz cuyas filas son los 344 vectores coordenados seguidos de los 3116 indicadores de progresiones de longitud 19. Si $x$ evita el umbral, cada entrada de $Px$ es un signo. Así, la suma con signos de tres filas de $P$, aplicada a $x$, tiene valor absoluto al menos uno.

Para relajar el problema, sustituimos cada signo por un vector real. Sea $X$ la matriz de esos vectores por filas. Para $v$ una fila de $P$, pedimos $`\|vX\|^2=1`$. Para cualquier fila entera con suma impar, podemos exigir $`\|vX\|^2\ge1`$ sin perder soluciones de signos. Comenzamos con las progresiones de cinco términos de pasos $4,8,12,16,24,28,32,36$. Esta selección penaliza configuraciones próximas a un patrón de periodo 20 observado en exploraciones previas. Ninguna propiedad especial del conjunto de pasos es necesaria para la demostración.

Con $B$ formada por $P$ y las filas adicionales, minimizamos

```math
\sum_{v\in P}(\|vX\|^2-1)^2+
\sum_{v\text{ adicional}}\min(0,\|vX\|^2-1)^2.
```

[El programa de búsqueda](../computo/buscar.py) usa L-BFGS-B, un cambio lineal de variables y 56 coordenadas inicialmente. Tras una ronda busca ternas firmadas con norma pequeña. Para dos filas con correlación de valor absoluto alto, se eligen sus signos para que la suma $y$ sea corta. La tercera fila se elige maximizando el producto escalar absoluto con $y$, con signo que reduzca la norma. Se añaden hasta 3600 restricciones por ronda. Se conservan las que están cerca de activarse y se pueden añadir coordenadas a $X$.

Para proponer los multiplicadores $w$, se usa $`\|vX\|^2-1`$ en las filas de $P$ y su parte no positiva en las restantes. El gradiente respecto de $X$ es $4 B^t\operatorname{diag}(w)BX$. El valor de la función objetivo o la convergencia numérica por sí solos no deciden la existencia de una coloración.

## Corregir y redondear

El [reajuste](../computo/ajustar.py) usa la reflexión $J$ del intervalo. La matriz

```math
H=\tfrac12\left(B^t\operatorname{diag}(w)B+J^tB^t\operatorname{diag}(w)BJ\right)
```

tiene la misma cota superior $s=\sum w$ sobre una coloración válida. Escribamos $M=P^tP+6I$, $c=3460+6\cdot344=5524$. Se tendría $x^tMx=c$. La matriz $H$ se puede modificar a $H-\alpha M$, con cota superior $s-\alpha c$. Basta hallar

```math
s/c<\alpha<\lambda_{\min}(H,M).
```

Aquí el autovalor es generalizado respecto de $M$. El programa separa los vectores simétricos y antisimétricos, y penaliza los autovalores que quedan por debajo de $s/c$ más un margen. La restricción de signo de los pesos adicionales se conserva durante el ajuste.

[La extracción](../computo/extraer.py) toma el punto medio para $\alpha$, multiplica los pesos por un factor positivo y redondea. El certificado impreso enumera las formas adicionales y sus reflejos, cada una con la mitad de su peso antes del redondeo. La [verificación exacta](certificado.md) vuelve a comprobar todas las condiciones a partir del texto.

## Repetición opcional

La búsqueda original utilizó Python 3.14.7, NumPy 2.5.5, SciPy 1.18.1, una sola hebra de OpenBLAS, semilla 42 y 15 rondas. Desde la raíz, en un entorno con uv, se puede ejecutar

```sh
uv venv --python 3.14.7 tmp/entorno
uv pip install --python tmp/entorno/bin/python numpy==2.5.5 scipy==1.18.1
tmp/entorno/bin/python computo/buscar.py tmp/origen.npz
tmp/entorno/bin/python computo/ajustar.py tmp/origen.npz tmp/ajustado.npz
tmp/entorno/bin/python computo/extraer.py tmp/ajustado.npz tmp/candidato.txt
python pruebas/independiente.py tmp/candidato.txt
python pruebas/certificado_paridad.py tmp/candidato.txt
```

La aritmética de coma flotante puede cambiar la selección de cortes entre equipos. El archivo versionado basta para revisar la prueba en cualquier instalación de Python compatible, aunque una nueva optimización no converja o produzca otros pesos.

## Extensión al caso de 23

Los programas admiten también [el valor exacto para 23](veintitres.md). Ahora la matriz inicial tiene 508 vectores coordenados y 5612 progresiones, con $c=6120+6\cdot508=9168$. Para penalizar configuraciones próximas al periodo 24 se usan formas de tres términos de pasos $8,16,32,40,56,64,80,88$. La búsqueda comienza en dimensión 64, añade hasta 4800 ternas por etapa y usa siete etapas. Con el mismo entorno se ejecuta

```sh
tmp/entorno/bin/python computo/buscar.py tmp/origen23.npz --k 23
tmp/entorno/bin/python computo/ajustar.py tmp/origen23.npz tmp/ajustado23.npz
tmp/entorno/bin/python computo/extraer.py tmp/ajustado23.npz tmp/candidato23.txt
python pruebas/independiente.py tmp/candidato23.txt
python pruebas/certificado_paridad.py tmp/candidato23.txt
```

En este equipo, una segunda ejecución completa desde la semilla 42 reprodujo byte por byte los certificados de 344 y de 508.

## Comprobaciones de los valores conocidos para 11, 13 y 17

Para revisar la fórmula para primos en todo su rango inicial se reprodujeron tres resultados ya publicados o anunciados. Los casos de 11 y 13 constan en [los certificados de Lystad](https://zenodo.org/records/21840279). Para 17 figura 274 en [DiscrepancyRecords](https://github.com/Leo-Y-Zhang/DiscrepancyRecords). En este proyecto los tres se comprueban con nuevos pesos, independientes de los ficheros de esas fuentes.

| Longitud | Umbral exacto | Formas adicionales | Margen entero tras restar cuadrados |
|---:|---:|---:|---:|
| 11 | 112 | 2446 | 676 367 133 506 |
| 13 | 158 | 9818 | 982 365 696 205 |
| 17 | 274 | 13 066 | 1 845 512 999 876 |

En [SmallPrimes.lean](../formal/Erdos176/SmallPrimes.lean) se comprueban las tres equivalencias para todo tamaño del intervalo. Los seis cálculos concretos de ejemplos y certificados utilizan `native_decide`. La [construcción común de la cota inferior](../formal/Erdos176/PrimeLower.lean) se comprueba por separado sin depender del compilador.

Los programas de cálculo aceptan cada longitud como parámetro. Desde el entorno descrito antes se puede ejecutar

~~~sh
for k in 11 13 17; do
    tmp/entorno/bin/python computo/buscar.py "tmp/base-$k.npz" --k "$k"
    tmp/entorno/bin/python computo/ajustar.py "tmp/base-$k.npz" "tmp/ajuste-$k.npz"
    tmp/entorno/bin/python computo/extraer.py "tmp/ajuste-$k.npz" "tmp/cota-$k.txt"
    cmp "tmp/cota-$k.txt" "resultados/cota${k}paridad.txt"
done
~~~

Una segunda búsqueda local con estos parámetros reprodujo los tres certificados byte por byte.
