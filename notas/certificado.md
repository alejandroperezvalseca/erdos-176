# Certificados de una cota para N(19,2)

Para la cota inferior, [el ejemplo de 343 posiciones](../verificar176.py) da $N(19,2)\ge344$. Es una variante de la construcción conocida para primos. La [búsqueda previa de Yotam Manor](https://github.com/yotammanor/erdos-176-n19) detalla las dificultades de certificar el valor conjeturado por SAT.

Para la cota superior usamos una combinación entera de cuadrados. Se puede verificar en segundos utilizando únicamente Python, sin instalar un optimizador. Desde la raíz del repositorio se ejecuta

```sh
python pruebas/certificado_paridad.py
```

El archivo [cota19paridad.txt](../resultados/cota19paridad.txt) empieza con dos enteros, $k=19$ y la longitud $N$ del intervalo. El verificador construye la forma cuadrática $Q$ descrita por las líneas siguientes.

1. Un peso entero por progresión de $k$ posiciones. Se ordenan por paso creciente y dentro de cada paso por inicio creciente. El peso multiplica el cuadrado de la suma de las variables correspondientes.
2. Un peso entero por posición, que multiplica el cuadrado de la variable en esa posición.
3. En cada línea adicional hay un peso negativo y pares «índice, coeficiente», con índices desde cero. El peso multiplica el cuadrado de la combinación lineal indicada. Se exige que la suma de sus coeficientes sea impar.

Si una coloración evita el umbral 2, por paridad cada suma de 19 signos vale $1$ o $-1$. Todos los cuadrados de los dos primeros grupos valen entonces uno, incluso los que llevan peso negativo. Cada combinación lineal del tercer grupo es un entero impar, por tanto su cuadrado es al menos uno y su contribución es a lo sumo su peso negativo.

Así, para esa coloración $f$, se tendría $Q(f)\le\sum w<0$. Sin embargo, la matriz de $Q$ es definida positiva, como certifica la comprobación siguiente. Esto es una contradicción. La única función de la búsqueda numérica fue proponer los enteros del archivo.

## Verificación con enteros

Se multiplica la matriz por $N^2>0$ para dejar margen al redondeo. Si el primer pivote es $p>0$, escribimos la matriz por bloques como

$$
\begin{pmatrix}p&v^t\\v&B\end{pmatrix}.
$$

Al completar el cuadrado, basta certificar que $B-vv^t/p$ es definida positiva. El programa continúa recursivamente con la matriz entera

$$
B'=B-\lfloor vv^t/p\rfloor-mI,
$$

donde el piso se toma entrada a entrada, incluso para cocientes negativos, y $m$ es la dimensión de $B$. La diferencia entre el complemento real y $B'$ es $mI-F$, donde cada entrada de la matriz simétrica $F$ está en $[0,1)$. Esta diferencia es semidefinida positiva, porque $z^t Fz\le(\sum_i |z_i|)^2\le m\sum_i z_i^2$. El redondeo solo hace más difícil que la prueba pase. Que todos los pivotes enteros sean positivos certifica la matriz original por inducción.

El [primer certificado](../resultados/cota19.txt), para longitud 361, usa solo los dos primeros grupos y se reproduce con `python pruebas/certificado_entero.py`.
