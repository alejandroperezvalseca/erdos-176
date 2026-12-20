# El último primo antes de la excepción

**$N(29,2)=814$.** Con este caso la fórmula $p(p-1)+2$ queda comprobada en todos los primos desde 11 hasta 29 inclusive. El [contraejemplo en 31](mersenne.md) es por tanto el primero en el rango propuesto.

## El ejemplo inferior

En 813 posiciones numeradas desde 1, ponemos signos alternos en la columna $1,30,\ldots,813$, empezando con $+1$. Las columnas que empiezan en $2,\ldots,15$ son positivas y las que empiezan en $16,\ldots,29$ son negativas. Cada una tiene paso 29.

Una progresión de longitud 29 y paso inferior a 29 visita todas las columnas por la primalidad de 29. Las 28 columnas fijas se cancelan. El paso 29 solo admite como inicio el 1 y su suma es uno. Los pasos superiores no caben. Esto cubre las 11 397 progresiones. La misma construcción se [demuestra para todos los primos impares](../formal/Erdos176/PrimeLower.lean).

## La cota superior

Supongamos que una sucesión $x$ de 814 signos evita el umbral. Sean $v$ los indicadores de las 11 426 progresiones y los 814 vectores coordenados. Se cumple $(v^t x)^2=1$ para todos ellos. Las 41 786 formas adicionales del [certificado](../resultados/cota29paridad.txt) tienen suma de coeficientes impar y peso negativo. Como $x$ solo toma los valores $\pm1$, esos cuadrados valen al menos uno.

Aplicando el [criterio de cuadrados enteros](certificado.md) a los pesos $w_v$ del archivo se tendría

```math
x^tQx\le \sum_v w_v=-8\,561\,999\,999\,986,\qquad
Q=\sum_v w_v vv^t.
```

Sin embargo, la descomposición $Q=LL^t+E$ da

```math
x^tQx\ge-\sum_{i,j}|E_{ij}|=-5\,189\,775\,339\,631.
```

La contradicción tiene margen $`3\,372\,224\,660\,355`$. El verificador por complementos de Schur obtiene 814 pivotes positivos, el menor de ellos $`468\,388\,454\,595\,856\,926`$.

## Reproducción

Los dos comandos siguientes usan solo la biblioteca estándar de Python.

~~~sh
python pruebas/independiente.py resultados/cota29paridad.txt
python pruebas/certificado_paridad.py resultados/cota29paridad.txt
~~~

El SHA-256 del archivo es `8e0d8238c500848e6b1dbfceb407c11146583efb52d6a961dbd89ec7ab3746e5`. Sus 54 026 pesos siguen el formato descrito [para 19](certificado.md).

La [búsqueda numérica](busqueda.md) parte de dimensión 72, añade hasta 6800 ternas firmadas por etapa y usa ocho etapas con semilla 42. Las formas iniciales de tres términos tienen pasos $10,20,40,50,70,80,100,110,130,140$. Para limitar la memoria, la matriz de correlaciones se obtiene por bloques de 256 filas. Con el entorno descrito en la nota de búsqueda se puede ejecutar

~~~sh
tmp/entorno/bin/python computo/buscar.py tmp/base29.npz --k 29
tmp/entorno/bin/python computo/ajustar.py tmp/base29.npz tmp/ajuste29.npz
tmp/entorno/bin/python computo/extraer.py tmp/ajuste29.npz tmp/cota29.txt
cmp tmp/cota29.txt resultados/cota29paridad.txt
~~~

La segunda ejecución de la búsqueda reprodujo el archivo byte por byte. El [verificador breve en C++](../pruebas/primos.cpp) vuelve a comprobar las dos desigualdades junto con los otros seis casos.

En [Upper29.lean](../formal/Erdos176/Upper29.lean), el cálculo `check814` comprueba con `native_decide` el margen exacto de la descomposición y `upper29` aplica el criterio general. La desigualdad inferior se deduce del argumento para primos sin recurrir a un cálculo nativo.
