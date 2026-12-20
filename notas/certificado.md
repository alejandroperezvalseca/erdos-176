# El valor exacto N(19,2) = 344

**Resultado.** En toda sucesión de 344 signos hay una progresión aritmética de 19 términos y paso positivo cuya suma tiene valor absoluto al menos tres. Existe una sucesión de 343 signos en la que todas las sumas correspondientes tienen valor absoluto uno. La paridad hace equivalentes los umbrales dos y tres para esta longitud impar.

Esta nota demuestra un valor concreto del [problema 176](https://www.erdosproblems.com/176). El ejemplo inferior se basa en una construcción conocida para primos. La parte que exige un certificado nuevo en esta investigación es la imposibilidad en 344. Queda por comprobar la prioridad y obtener revisión externa.

## 1. Ejemplo en 343

Se distribuyen los enteros $1,\ldots,343$ por su residuo módulo 19. En la columna que empieza en 1 se alternan los signos, empezando en $+1$. En las columnas que empiezan en $2,\ldots,10$ se pone siempre $+1$ y en las que empiezan en $11,\ldots,19$ siempre $-1$.

Una progresión de paso entre 1 y 18 contiene exactamente un representante de cada columna porque 19 es primo. Las 18 columnas constantes suman cero. La única progresión de paso 19 que cabe es la columna que empieza en 1, con diez signos positivos y nueve negativos. No caben pasos mayores. Esto cubre las 3097 progresiones y demuestra $N(19,2)\ge344$.

## 2. Contradicción en 344

Sea $x\in\{-1,1\}^{344}$ una coloración que evita el umbral. Para cada una de las 3116 progresiones $P$ de longitud 19, su vector indicador $v_P$ cumple $(v_P^t x)^2=1$, ya que una suma impar con valor absoluto menor que dos es $\pm1$. También $(e_i^t x)^2=1$ para cada vector coordenado.

Añadimos 26 292 vectores enteros $v$ cuya suma de coordenadas es impar. Siempre se cumple $v^tx\equiv\sum_i v_i\pmod2$, por lo que $(v^t x)^2\ge1$. Usamos un peso entero $w_v$ para cada aparición de un vector, de signo libre en las dos primeras familias y negativo en la tercera. Definimos

$$
Q=\sum_v w_v vv^t,\qquad s=\sum_v w_v.
$$

Bajo nuestra hipótesis, $x^tQx\le s$. Los datos del [certificado](../resultados/cota19paridad.txt) dan exactamente

$$
s=-2\,762\,000\,000\,052.
$$

Por otra parte, el procedimiento entero de la sección 3 descompone $Q=LL^t+E$ con

$$
\sum_{i,j}|E_{ij}|=235\,624\,849\,994.
$$

Por tanto $x^t Qx=\lVert L^t x\rVert_2^2+x^t E x\ge-235\,624\,849\,994>s$. La contradicción deja un margen de $2\,526\,375\,150\,058$. De aquí se sigue $N(19,2)\le344$. Junto con el ejemplo, **$N(19,2)=344$**.

## 3. Verificación reproducible

Desde la raíz, el siguiente programa verifica ambos lados usando solo la biblioteca estándar de Python.

```sh
python pruebas/independiente.py
```

[El programa](../pruebas/independiente.py) enumera los pares de extremos cuya diferencia es divisible por 18. Construye la matriz completa $Q$ y empieza con $E=Q$. Para $i=0,\ldots,343$, calcula $p=\lfloor\sqrt{E_{ii}}\rfloor$ con raíz entera, pone $v_j=0$ para $j<i$, $v_i=p$ y

$$
v_j=\left\lfloor\frac{E_{ji}+\lfloor p/2\rfloor}{p}\right\rfloor\quad(j>i).
$$

Sustituye $E$ por $E-vv^t$ y conserva **todas** las entradas residuales. Las columnas $v$ elegidas constituyen $L$. La exactitud solo depende de las restas y de la cota final sobre la suma de valores absolutos. Cualquier otro conjunto de columnas que deje error suficientemente pequeño sería igualmente válido.

### Formato del certificado

El archivo es texto ASCII. La primera línea contiene $19$ y $344$. Las restantes líneas se interpretan en este orden.

1. Un peso entero por progresión en orden de paso creciente y dentro de cada paso por inicio creciente.
2. Un peso entero por posición, en orden creciente.
3. En cada línea adicional, un peso negativo y pares «índice, coeficiente», con índices desde cero. El vector es cero en las posiciones omitidas. La suma de sus coeficientes tiene que ser impar.

El SHA-256 del archivo verificado es `c0c7b238e2fa254f649403a91bb260fdae824e4ca20e920f88bbd589e0b7e60b`. La búsqueda numérica solo propone los enteros. [Se puede repetir por separado](busqueda.md).

### Verificación formal

[El teorema `Erdos176.exact19`](../formal/Erdos176/Nineteen.lean) establece que un intervalo de longitud $n$ fuerza el umbral dos para $k=19$ si y solo si $344\le n$. El [teorema general de suficiencia](../formal/Erdos176/Cert/Forms.lean) es válido para cualquier entrada de los tres tipos y cualquier longitud impar. Lean comprueba que cada término contribuye a lo sumo su peso si la coloración evita el umbral, y que [restar cuadrados](../formal/Erdos176/Cert/Check.lean) solo reduce la forma cuadrática. La corrección del argumento es independiente del optimizador y de que el lector de texto interprete la intención de los autores.

```sh
cd formal
lake build Erdos176.Nineteen
```

El cálculo de las sumas del ejemplo y la comprobación del margen concreto se hacen con `native_decide`. La salida de `#print axioms` registra `Lean.ofReduceBool` y `Lean.trustCompiler` además de los tres axiomas habituales. La prueba general de suficiencia usa solo `propext`, `Classical.choice` y `Quot.sound`. Para forzar que se vuelva a leer el archivo tras modificarlo, se puede actualizar la fecha del módulo con `touch Erdos176/Nineteen.lean` y volver a compilar desde un directorio de compilación limpio.

### Segunda prueba de la cota superior

```sh
python pruebas/certificado_paridad.py
```

[Otro verificador](../pruebas/certificado_paridad.py) enumera por paso e inicio, almacena la mitad superior y demuestra que $Q$ es definida positiva. Se multiplica la matriz por $344^2$ para facilitar el redondeo. Si el primer pivote es $p>0$, escribimos la matriz por bloques como

$$
\begin{pmatrix}p&v^t\\v&B\end{pmatrix}.
$$

Por el complemento de Schur, basta demostrar que $B-vv^t/p$ es definida positiva. El programa pasa a la matriz entera $B'=B-\lfloor vv^t/p\rfloor-mI$, donde el piso se toma entrada a entrada, incluso para cocientes negativos, y $m$ es la dimensión de $B$. La diferencia entre el complemento real y $B'$ es $mI-F$, con $0\le F_{ij}<1$. Esta diferencia es semidefinida positiva, ya que $z^t Fz\le(\sum_i |z_i|)^2\le m\sum_i z_i^2$. Los 344 pivotes enteros obtenidos son positivos. El mínimo es $46\,632\,292\,513\,504\,587$. Por inducción $Q$ es definida positiva.

## 4. Antecedentes y alcance

- [T. Alexander Lystad, Zenodo 21840279](https://zenodo.org/records/21840279), con una coloración de 343 posiciones y resultados anteriores para otros $k$.
- [Yotam Manor, búsqueda SAT para 19](https://github.com/yotammanor/erdos-176-n19). La página consultada identifica 344 como valor conjeturado y explica qué verificaciones de insatisfacibilidad quedaban pendientes en sus dos rutas.
- [Leo Y. Zhang, DiscrepancyRecords](https://github.com/Leo-Y-Zhang/DiscrepancyRecords) y [OEIS A398541](https://oeis.org/A398541) para los valores precedentes.
- El [descarte parcial de hasta seis columnas variables](seis.md) y el [primer certificado para 361](../resultados/cota19.txt) son trabajos previos de este repositorio. La prueba del valor exacto no requiere SAT, los descartes parciales ni una hipótesis sobre cuántas columnas varían.
