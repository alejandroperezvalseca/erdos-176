# La cota cuadrática de Goss

Sea $S(a,d)=\sum_{j=0}^{k-1}x_{a+jd}$ para una fila $x$ de $n=k^2$ números. Aquí numeramos desde **cero**, con $0\le a\le n-1-(k-1)d$ y $d\ge1$. [M. J. Goss, Jr.](https://zenodo.org/records/21430486) propone que, si $k\ge2$ y todos los $x_i$ son signos, siempre se puede conseguir $|S(a,d)|\ge2$.

Esta nota da una condición suficiente con pesos explícitos y una manera de verificarla para cada tamaño. La [demostración para todas las longitudes](../notes/square.md) usa estas matrices en un intervalo finito. [Lean cubre todos los casos de 2 a 31](../formal/Erdos176/Goss/Initial.lean) con cálculo nativo. El caso par ya se deduce de Spencer. Damos una prueba breve y su formalización.

Los [pivotes comprobados](../resultados/goss.txt) cubren todos los impares de 3 a 201. En particular la [construcción inferior](mersenne.md) y esta cota superior dan **$N(63,2)=3969$** y **$N(127,2)=16129$**.

El verificador utiliza una [segunda fórmula de pesos](../notes/goss.md#a-second-choice-of-weights) desde $185$. Ambas fórmulas dan valor $-1$ si la fila evita la discrepancia dos.

## Caso par

Si se evitara el umbral, cada progresión sumaría cero por paridad. Al restar dos ventanas consecutivas con paso uno se obtiene $x_{i+k}=x_i$ para todos los índices admisibles. Así, la progresión $0,k,2k,\ldots,(k-1)k$ es monocromática y su suma tiene valor absoluto $k$. Contradicción. Véase [even_case](../formal/Erdos176/Goss/Reduction.lean).

## Una sola desigualdad para los impares desde 11

Sean $h=(k+1)/2$ y $`b_i=\min(i+1,k-1,n-i)+k\,\mathbf{1}_{h\mid i}`$. Consideremos la forma cuadrática

```math
Q_k(x)=2\sum_{d=1}^{k}\sum_{a=0}^{n-1-(k-1)d} S(a,d)^2
+(k-3)S(0,k+1)^2-\sum_{i=0}^{n-1}b_i x_i^2.
```

**Lema.** Si $Q_k(x)\ge0$ para todo $x$ entero, la conjetura de Goss vale para $k$.

Los pasos de 1 a $k$ producen $(k^3+k)/2$ progresiones en total. El paso $k+1$ solo admite el inicio cero. El peso total asignado a las progresiones es, por tanto, $k^3+2k-3$. Por otra parte,

```math
\sum_i b_i
=\sum_{t=0}^{k-2}(k^2-2t)+k(2k-1)
=k^3+2k-2.
```

La primera suma cuenta las capas del mínimo y hay $2k-1$ múltiplos de $h$ contando el cero. Si una fila de signos evitara el umbral, cada progresión tendría suma de cuadrado uno, por ser impar la longitud. Resultaría $Q_k(x)=-1$. Esto prueba el lema.

La [reducción en Lean](../formal/Erdos176/Goss/Reduction.lean) solo emplea los axiomas habituales de mathlib. En ella los índices comienzan en uno y el mínimo se escribe como suma sobre los intervalos anidados. La [formalización de los cuatro casos pequeños](../formal/Erdos176/Goss/Small.lean) utiliza también el compilador mediante native_decide. El teorema of_large_odd deja la no negatividad para todo impar $k\ge11$ como hipótesis explícita.

### Por qué se distingue el paso final

El paso $k+1$ entra en juego exactamente al llegar a $k^2$. Sin él, los vectores unitarios $z_i=\exp(2\pi\mathrm{i}i/(k+1))$ tienen suma de norma uno en cada progresión de longitud $k$. Basta sumar un término más y usar la serie geométrica. Un argumento basado solo en una forma semidefinida de cuadrados de esas progresiones y de las coordenadas nunca podría separarlos de una hipotética fila de signos. Se puede evaluar la forma sobre la parte real y la imaginaria y sumar los resultados. El paso final, en cambio, repite el mismo vector $k$ veces.

El suplemento de la diagonal se aplica a los índices de esa última progresión y a sus puntos medios. Los pesos surgieron al estudiar numéricamente el problema para vectores unitarios. El verificador usa la fórmula escrita arriba sin optimizar nada.

## Cuatro casos pequeños

Para $k=3,5,7,9$ usamos la tabla siguiente. Ponemos $`c_i=\min(i+1+e,B,n-i+e)+C\,\mathbf{1}_{h\mid i}`$, $M=\sum_i c_i$ y $P=k^3+k+w$.

| $k$ | $B$ | $C$ | $e$ | $w$ |
|---:|---:|---:|---:|---:|
| 3 | 5 | 3 | 0 | 2 |
| 5 | 10 | 3 | 0 | 2 |
| 7 | 18 | 13 | 1 | 4 |
| 9 | 10 | 7 | 1 | 4 |

Comprobamos que la forma con peso $2M$ para los pasos de 1 a $k$, peso $wM$ para el paso final y diagonal a restar $P c_i$ es definida positiva. Una fila de signos que evitara el umbral daría valor cero. En Lean se resta además una unidad en cada diagonal y se amplifica la forma para aplicar el [criterio de error total](certificado.md).

## Comprobación exacta

El [programa en C++](../pruebas/goss.cpp) no lee ficheros de pesos. Se compila desde la raíz y admite un tamaño impar o un intervalo de extremos impares.

~~~sh
mkdir -p tmp
g++ -O3 -march=native -std=c++17 pruebas/goss.cpp -o tmp/goss-check
tmp/goss-check 3 201
~~~

Cada línea da $k$ y los dos mínimos de los pivotes enteros descritos abajo. Una salida de error indica un cálculo inconcluso. El [programa en Python](../pruebas/goss_directo.py) construye las progresiones por sus extremos y comprueba la matriz completa mediante [complementos de Schur con redondeo conservador](certificado.md). Esta vía es más lenta y solo necesita la biblioteca estándar.

~~~sh
python3 pruebas/goss_directo.py 3 5 7 9 11 13 15
~~~

### Construcción y reflexión

Sea $A$ la matriz simétrica de la forma. Para cada paso $d\le k$ y cada par $i,j=i+rd$, con $0\le r\le k-1$, la posición de $i$ en una progresión que los contenga puede ser cualquier entero entre

```math
\max(0,k-1-\lfloor(n-1-i)/d\rfloor)
\quad\text{y}\quad
\min(k-1-r,\lfloor i/d\rfloor).
```

Se suma el peso tantas veces como posibilidades haya, incluidas las diagonales $r=0$. Falta añadir el último paso y restar la diagonal prescrita.

La reflexión $i\mapsto n-1-i$ conserva $A$. Las partes simétrica y antisimétrica de un vector no tienen término cruzado. Si $m=(n-1)/2$, las dos matrices que hay que comprobar tienen entradas $A_{ij}\pm A_{i,n-1-j}$ para $i,j<m$. Para la parte simétrica se añade una columna de entradas $2A_{im}$ y una diagonal central $2A_{mm}$. En efecto, se evalúa sobre el vector con entradas $y_i$ en la primera mitad, $2y_m$ en el centro y las entradas de la primera mitad reflejadas en la segunda, y se divide la forma por dos. Para la parte antisimétrica el centro es cero.

### Certificado de positividad con enteros

Sea $B$ uno de los dos bloques y $s$ su tamaño. Se multiplica por un entero positivo para que el mayor valor absoluto posible de una entrada inicial sea $2^{62}-1$. Con $R=(s-1)2^{30}+1$, en cada paso se toma el primer pivote restante $a$ y se exige $a>R$. Si $p=\lfloor\sqrt{a-R}\rfloor$, se resta el cuadrado de un vector que comienza con $p$ y cuyas demás entradas son las entradas de la columna divididas por $p$, redondeadas al entero más próximo. Los pasos posteriores ya no tocan esa fila ni esa columna.

Al final, cada diagonal residual vale al menos $R$ y cada entrada fuera de la diagonal tiene valor absoluto a lo sumo $p/2\le2^{30}$. Por la desigualdad $2|uv|\le u^2+v^2$, la forma residual es definida positiva. Al volver a sumar los cuadrados se mantiene la positividad.

El programa comprueba que las componentes de los vectores tienen módulo menor que $2^{31}$ y que la suma de sus cuadrados en cada coordenada no excede la diagonal inicial. Por Cauchy-Schwarz, cualquier suma parcial de productos entre dos coordenadas tiene módulo a lo sumo $2^{62}-1$. La diferencia con la entrada inicial cabe en un entero con signo de 64 bits. Las actualizaciones se agrupan en paneles para reutilizar la memoria. Antes del reescalado se limita $k$ a 401, de modo que incluso las filas especiales de los cuatro casos pequeños caben holgadamente.
