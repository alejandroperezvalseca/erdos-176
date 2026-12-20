# El valor exacto N(31,2) = 961

La [construcción de periodo 32](mersenne.md) demuestra $N(31,2)\ge961$ y refuta por sí sola la fórmula universal para primos. Aquí probamos la desigualdad contraria con un certificado de 15 873 enteros.

## Imposibilidad en 961

Si $x$ fuera una sucesión de 961 signos que evita el umbral, la suma sobre cada progresión de 31 términos tendría valor absoluto uno por paridad. Los pasos posibles son $1,\ldots,32$. Hay

```math
\sum_{d=1}^{32}(961-30d)=14\,912
```

progresiones. Tomemos los 14 912 vectores indicadores de esas progresiones, en orden creciente de paso y dentro de cada paso por inicio, seguidos de los 961 vectores coordenados. Para cada uno se tiene $(v^t x)^2=1$.

Sean $w_v$ los enteros del [certificado](../resultados/cota31.txt), en ese mismo orden tras la cabecera. La matriz $Q=\sum_v w_v vv^t$ debe satisfacer

```math
x^tQx=\sum_v w_v=-42\,914\,536\,388\,245.
```

Sin embargo, la [descomposición por cuadrados enteros](certificado.md) obtiene $Q=LL^t+E$ con

```math
x^tQx\ge-\sum_{i,j}|E_{ij}|=-364\,291\,483\,448.
```

El margen de contradicción es $`42\,550\,244\,904\,797`$. Un segundo cálculo mediante complementos de Schur prueba que $Q$ es definida positiva. Los 961 pivotes de la versión con redondeos conservadores son positivos y el menor es $`231\,220\,688\,157\,451\,860`$. Concluimos que **$N(31,2)=961$**.

## Comprobación y reproducción

Estos dos cálculos usan Python y aritmética entera. El primero también comprueba la sucesión inferior.

~~~sh
python pruebas/independiente.py resultados/cota31.txt
python pruebas/certificado_entero.py resultados/cota31.txt
~~~

El SHA-256 del archivo es `b62e2f8aae3d8f6bcc5de8694738a9a9ae68480ae56d6e9038747f8b113d574e`. Para reproducir la búsqueda se pueden reutilizar las versiones de NumPy y SciPy de [la nota de cálculo](busqueda.md).

~~~sh
tmp/entorno/bin/python computo/cuadrado.py tmp/repetida31.txt
python pruebas/independiente.py tmp/repetida31.txt
~~~

El [programa](../computo/cuadrado.py) usa las filas de coordenadas y progresiones de una matriz $B$ y minimiza $`\sum_v(\|v^t X\|^2-1)^2`$ en dimensión 64. La búsqueda emplea la semilla 42 y 160 iteraciones de L-BFGS-B. Los residuos proponen los pesos. Se promedian con los de la reflexión del intervalo, se suma a la matriz $0{,}0016(B^tB+9I)$ y se redondean los pesos tras multiplicar por $10^{12}$. Una segunda ejecución local reprodujo el archivo byte por byte. La prueba solo necesita los enteros obtenidos.

## Comprobación formal

El [teorema exact31](../formal/Erdos176/ThirtyOne.lean) afirma que se fuerza una discrepancia de al menos dos en longitud 31 si y solo si el intervalo mide al menos 961. La [refutación de la fórmula para primos](../formal/Erdos176/Mersenne.lean) usa solo los axiomas habituales de mathlib. La [cota superior](../formal/Erdos176/Upper31.lean) usa además `native_decide` para comprobar el margen, por lo que también depende del compilador de Lean. Desde una copia limpia, con las dependencias del proyecto disponibles, se puede comprobar el teorema mediante

~~~sh
cd formal
lake build Erdos176.ThirtyOne
~~~

## Por qué este certificado encaja justo en 961

Para cualquier $k\ge2$ y $N\le k^2-1$, cada paso admisible es menor que $k+1$. Consideremos los vectores unitarios del plano representados por $z_j=\exp(2\pi i j/(k+1))$. Para un paso admisible, la suma de $k+1$ vectores vale cero por la serie geométrica. Así, la suma de los primeros $k$ tiene norma uno.

Por tanto, si $Q$ fuera una combinación de cuadrados de coordenadas y progresiones con suma de pesos negativa, la suma de sus evaluaciones en las dos coordenadas reales de esos vectores sería negativa. Es imposible que $Q$ sea semidefinida positiva. Incluso la cota con error absoluto anterior sería insuficiente, ya que el producto escalar de dos vectores unitarios tiene módulo a lo sumo uno.

En 961 aparece por primera vez el paso 32 y se rompe esta obstrucción. Para [19](certificado.md) y [23](veintitres.md) las cotas exactas están por debajo de $k^2$ y los certificados usan restricciones adicionales de paridad.
