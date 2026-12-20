# El valor exacto N(23,2) = 508

Para $k=23$ aplicamos el [mismo criterio de cuadrados enteros](certificado.md) usado en $k=19$. Lo que cambia son la dimensión, la lista de progresiones y los coeficientes del [certificado para 508](../resultados/cota23paridad.txt).

## Las dos desigualdades

En $[1,507]$ alternamos signos, empezando en $+1$, en la columna que empieza en 1 y tiene paso 23. Todas las columnas que empiezan en $2,\ldots,12$ son positivas y todas las que empiezan en $13,\ldots,23$ son negativas. Como 23 es primo, cada paso entre 1 y 22 visita una vez cada columna. El paso 23 solo admite la columna que empieza en 1 y ningún paso mayor cabe. Las 5589 progresiones tienen suma $1$ o $-1$. El [registro de Lystad](https://zenodo.org/records/21840279) ya recoge la cota inferior 508.

En $[1,508]$, si una coloración de signos $x$ evita el umbral, cada una de las 5612 sumas de 23 signos tiene cuadrado uno. Las 508 coordenadas también tienen cuadrado uno. Añadimos 27 792 formas enteras cuya suma de coeficientes es impar y cuyo cuadrado, por tanto, vale al menos uno.

Para $Q=\sum_v w_v vv^t$ con los pesos del archivo, las formas adicionales llevan peso negativo. Se tendría

```math
x^tQx\le\sum_v w_v=-4\,583\,999\,999\,908.
```

Pero la [descomposición entera](../pruebas/independiente.py) $Q=LL^t+E$ da

```math
x^tQx\ge-\sum_{i,j}|E_{ij}|=-824\,542\,391\,235.
```

La contradicción tiene un margen de $`3\,759\,457\,608\,673`$. El verificador por complementos de Schur obtiene 508 pivotes positivos, el menor de ellos $`134\,176\,280\,648\,350\,643`$. Así **$N(23,2)=508$**.

## Comprobación

Desde la raíz, cada comando de Python utiliza solo la biblioteca estándar. El primero comprueba ambos lados y el segundo vuelve a comprobar la cota superior.

```sh
python pruebas/independiente.py resultados/cota23paridad.txt
python pruebas/certificado_paridad.py resultados/cota23paridad.txt
cd formal
lake build Erdos176.TwentyThree
```

El [teorema `Erdos176.exact23`](../formal/Erdos176/TwentyThree.lean) establece que el umbral se fuerza si y solo si el intervalo tiene al menos 508 términos. Los dos cálculos concretos utilizan `native_decide`, con las mismas dependencias del compilador que en el caso de 19.

El SHA-256 del archivo verificado es `69be12257ca33d9a9eb7e0ecc8ce3ea9d4f0c04aae720663f8ab96f7e56b4689`. La [búsqueda numérica](busqueda.md) se repitió localmente con idéntico resultado. Las dos igualdades son compatibles con la fórmula conjeturada $N(p,2)=p(p-1)+2$ para primos $p\ge11$. El [contraejemplo en 31](mersenne.md) refuta esa fórmula general.
