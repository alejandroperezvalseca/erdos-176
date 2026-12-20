# Clasificación de los contraejemplos de periodo corto

**Teorema.** Sean $k\ge7$ impar y $N=k(k-1)+2$. Supongamos que los primeros $N$ signos de una sucesión de periodo $T$, con $1\le T\le 2k$, evitan toda suma de valor absoluto al menos dos sobre progresiones de longitud $k$. Entonces se dan simultáneamente estas tres condiciones.

1. El periodo $T$ es $k+1$.
2. $k+1$ es una potencia de dos.
3. $f(x+T/2)=-f(x)$ para todo $x$.

Recíprocamente, las tres condiciones bastan. Se obtienen precisamente $2^{(k+1)/2}$ sucesiones en el caso permitido, pues se puede escoger libremente la primera mitad del periodo. No se supone que $T$ sea el periodo mínimo. Una palabra finita con periodo $T$ se puede extender periódicamente a todos los índices.

En particular, entre los primos $p\ge11$ la [fórmula para primos](mersenne.md) tiene contraejemplos de periodo a lo sumo $2p$ exactamente en los primos de Mersenne. El teorema deja abiertas las coloraciones con periodos mayores y, por tanto, la situación de los demás primos en general.

## 1. Suma de cuadrados en el grupo cíclico

Numeramos desde cero. En esta sección todos los índices se toman módulo $T$. Definimos

```math
S_d(a)=\sum_{j=0}^{k-1}f(a+jd),\qquad
E=\sum_{d=0}^{T-1}\sum_{a=0}^{T-1} S_d(a)^2.
```

Al desarrollar, los términos diagonales aportan $kT^2$. Para $i<j$, escribiendo $b=j-i$ y cambiando $a$ por $a+id$, la contribución de ese par antes de multiplicar por dos es

```math
\sum_{a,d} f(a)f(a+bd)
=\frac1T\sum_a\left(\sum_d f(a+bd)\right)^2\ge0.
```

Para la identidad, desarrollamos el cuadrado de la derecha y trasladamos simultáneamente el inicio y la diferencia de los dos índices de suma. Para cada primer índice fijo queda la suma de la izquierda. Por tanto $E\ge kT^2$.

El paso cero aporta $Tk^2$. Las contribuciones para $d$ y $T-d$ coinciden por inversión de la progresión. Si cada paso no nulo aportara a lo sumo $T$ tendríamos $E\le Tk^2+T(T-1)$. En general, si $R$ es el exceso sobre esta última cantidad,

```math
T(k-1)(T-k-1)\le R.
\qquad (1)
```

## 2. Qué pasos cubre el intervalo finito

Un periodo $T\le k$ produce una progresión monocromática de paso $T$ que cabe en el intervalo. Así $T\ge k+1$.

Para $1\le d\le k-2$ hay $N-(k-1)d\ge2k$ inicios, suficientes para todos los residuos. Por hipótesis $S_d(a)^2=1$ para cada uno. Si $T\le2k-3$, la inversión cubre todos los demás pasos no nulos, $R=0$ y (1) implica $T\le k+1$.

**Periodos $2k-2$ y $2k-1$.** Solo quedan el paso $k-1$ y su inverso. Están comprobados los inicios $0,\ldots,k$ para $d=k-1$. Para cualquier otro $a<T$, el inicio $a-(k-1)$ pertenece a ese intervalo. Al desplazar una progresión un puesto, su suma varía a lo sumo en dos. Así $|S_{k-1}(a)|\le3$ y $R\le16T$. Por (1) se exigiría $(k-1)(k-3)\le16$, imposible desde $k=7$.

**Periodo $2k$.** El paso $k-1$ tiene ciclos de longitud $k$, ya que $\gcd(2k,k-1)=2$ para $k$ impar. Las sumas solo dependen de la paridad del inicio, de modo que las dos están comprobadas. Queda el paso $k$. Los inicios 0 y 1 caben en el intervalo y sus sumas valen $\pm1$. También las de $k$ y $k+1$, porque el paso $k$ alterna entre dos posiciones y la suma al cuadrado no cambia al intercambiarlas. Para los otros $2k-4$ inicios basta $|S_k|\le k$. Se deduce

```math
2k(k-1)^2\le R\le(2k-4)(k^2-1).
```

El extremo izquierdo supera al derecho en $4(k-1)$. Esta contradicción completa la prueba de $T=k+1$.

## 3. Cuándo funciona el periodo $k+1$

Todos los pasos $0<d<T$ satisfacen $|S_d(a)|=1$ para todo inicio. El paso $T/2$ obliga a que los dos signos de cada par de posiciones opuestas sean contrarios.

Fijemos un paso $0<d<T$. En un recorrido de $T$ términos, la suma $A$ no cambia al desplazar el inicio un puesto de la progresión. Al quitar cualquiera de sus términos $u$, los demás forman una progresión de $k$ términos en el ciclo, por lo que $|A-u|=1$. Si $A\ne0$, esto obliga a que todos los signos sean iguales, lo que contradice $k>1$. Luego $A=0$.

Si $T$ tuviera un divisor impar $r>1$, el paso $T/r$ recorrería $T/r$ veces el mismo ciclo de longitud impar $r$. Su suma no podría ser cero. Por tanto $T$ es potencia de dos. En sentido contrario, la [prueba por emparejamiento](mersenne.md) funciona siempre que las dos mitades sean opuestas. Esto prueba la suficiencia y el recuento.

## Comprobación formal

En [Classification.lean](../formal/Erdos176/Period/Classification.lean), el teorema `Erdos176.Period.classify` prueba la equivalencia para cada sucesión periódica y `Erdos176.Period.exists_short` da la equivalencia de existencia. El [segundo momento](../formal/Erdos176/Period/Energy.lean), los [pasos de borde](../formal/Erdos176/Period/Lines.lean), el [periodo doble](../formal/Erdos176/Period/Double.lean), la [restricción del periodo](../formal/Erdos176/Period/Size.lean) y [la reducción por bisección](../formal/Erdos176/Period/Balance.lean) se verifican simbólicamente. El recuento de palabras es la consecuencia elemental de poder escoger libremente la primera mitad.

El [enunciado para intervalos finitos](../formal/Erdos176/Period/Finite.lean) tiene exactamente los índices positivos del problema. El teorema `Erdos176.Period.finite_classification` solo presupone que los signos se repiten al desplazar $T$ posiciones cuando ambos índices están dentro del intervalo. Demuestra que la extensión cíclica coincide con la palabra dada y transporta las dos direcciones de la equivalencia.
