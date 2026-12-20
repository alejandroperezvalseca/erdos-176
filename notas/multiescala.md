# Una mejora logarítmica al comparar varios desplazamientos

**Dos versiones.** La primera usa todas las distancias cortas y da la constante asintótica 8 en papel. La segunda utiliza potencias de dos y da una cota entera [verificada en Lean](../formal/Erdos176.lean). Ambas se apoyan en la identidad de cuadrados del [segundo momento](cotas.md).

Para $k\to\infty$ se obtiene

```math
N(k,\sqrt k)\le (8+o(1))\,\frac{k^{5/2}}{\log k}.
```

Usaremos $R=\sqrt k$, $n=N+1$, $T=(n^3-n)/6$,
$w_q(a,d)=a(n-a-qd)$ y $W_q=\sum_{a,d}w_q(a,d)$, donde se suman $a,d\ge1$ con $a+qd<n$. El índice $q$ es el número de pasos. Escribimos $S(a,d)$ para la suma de $k$ signos. Suponemos $|S|\le R$ en todas las progresiones de longitud $k$. De la nota base tenemos

```math
\sum_{a,d} w_{k-1}(a,d)\big(k-S(a,d)^2\big)\le k(k-1)T/2,
\qquad \frac{W_q}T\ge \frac{n-1/n}{4q}-\frac12. \qquad (1)
```

Fijamos $C>0$ independiente de $k$ y tomamos $N=\lceil C k^{5/2}/\log k\rceil$. Demostraremos que la existencia de tales signos implica $C\le 8+o(1)$. Todas las estimaciones que siguen son uniformes para los índices indicados, con constantes que pueden depender de $C$.

## 1. Correlaciones entre dos posiciones distintas

Sea $H=\lfloor R/\log k\rfloor$, $q=k+H-1$ y $0\le i<j\le q$. Definimos

```math
B_{ij}=\sum_{a,d}w_q(a,d)f(a+id)f(a+jd).
```

Usamos la misma descomposición que en el lema de pares de la nota base, ahora con $q+1$ posiciones. En cada clase módulo $j-i$, aparecen intervalos de $m$ puntos de esa clase, coeficientes no negativos $c$ y sumas de signos $Z$ en esos intervalos. Se tienen las identidades

```math
\sum c Z^2=T+2B_{ij},\qquad \sum c m^2=T+2W_q,
\qquad \sum c=T-\frac{(n-q)^3-(n-q)}6.
```

La primera es la descomposición del lema, y la segunda su aplicación a la función constante uno. Para la tercera, se suma la diagonal de la matriz y se resta la suma de las entradas inmediatamente encima de ella, dentro de cada clase. Cada intervalo de $m$ puntos contribuye $m-(m-1)=1$ veces su coeficiente. La superdiagonal corresponde al paso $d=1$, de peso total $((n-q)^3-(n-q))/6$. En particular $\sum c\le 3qT/n$ cuando $1\le q<n$, por expansión.

Partimos el intervalo de cada clase en bloques de $k$ términos y un posible resto. Los bloques completos tienen paso $j-i$, de modo que $|Z|\le m/R+k$. En consecuencia,

```math
0\le T+2B_{ij}\le\frac2k(T+2W_q)+\frac{6k^2q}n T .
```

Como $T/W_q=O(q/n)$ por (1), resulta

```math
\max_{i < j}|B_{ij}|/W_q=O((\log k)^2/k).
\qquad (2)
```

## 2. Variación vista a varias escalas

Para $1\le h\le H$ sea $D_h(a,d)=S(a+hd,d)-S(a,d)$, con el dominio común $a+qd<n$. Al cancelar los términos compartidos quedan exactamente $2h$ posiciones con coeficiente $1$ o $-1$. Al elevar al cuadrado y aplicar (2),

```math
\sum_{a,d}w_q D_h^2
\ge W_q\left(2h-O\left(h^2 (\log k)^2/k\right)\right).
```

Al dividir por $h^2$ y sumar,

```math
\mathcal E:=\sum_{h=1}^H h^{-2}\sum_{a,d}w_q D_h^2
\ge W_q\big(2\log H-O(1)-O(H(\log k)^2/k)\big)
\ge (1-o(1))W_q\log k. \qquad (3)
```

## 3. Cargar la variación al déficit de cada ventana

Para $|x|\le R$ definimos $r(x)=R-|x|$. Dos sumas consecutivas a distancia $h$ cumplen $|x-y|\le 2h$. Para $h\le H\le R/3$,

```math
(x-y)^2\le \min(4h^2,r(x)^2)+\min(4h^2,r(y)^2).
```

Si tienen el mismo signo, la diferencia absoluta está acotada por el mayor de los dos valores de $r$. Si tienen signos opuestos, $r(x)+r(y)\ge2R-2h\ge4h$, así que uno de ellos vale al menos $2h$.

Cargamos el primer mínimo a la ventana inicial y el segundo a la final. Ambas ventanas tienen peso propio $w_{k-1}$ al menos $w_q$ porque están contenidas en la progresión de $q+1$ puntos. Para $h$ fijo, la traslación de inicios $a\mapsto a+hd$ es inyectiva al conservar $d$. Así

```math
\mathcal E\le 2\sum_{a,d} w_{k-1}(a,d) F_H(r(S(a,d))),
\qquad F_H(r)=\sum_{h=1}^H \min(4,r^2/h^2).
```

Tenemos $F_H(r)\le4\min(H,r)$, pues la integral en $(0,\infty)$ de la función decreciente $u\mapsto\min(4,r^2/u^2)$ es $4r$. Como $r(2R-r)$ crece en $[0,R]$,

```math
\min(H,r)\le \frac{r(2R-r)}{2R-H}.
```

Esta última desigualdad se comprueba por separado para $r\le H$ y $r\ge H$. Aplicando (1),

```math
\mathcal E\le\frac{8}{2R-H}\sum_{a,d} w_{k-1}(k-S^2)
\le\frac{4k(k-1)}{2R-H}T=(2+o(1))k^{3/2}T. \qquad (4)
```

Por (1) y (3), $\mathcal E\ge(C/4-o(1)) k^{3/2}T$. Comparar con (4) da $C\le8+o(1)$. Fijando cualquier $C>8$ obtenemos una contradicción para todo $k$ suficientemente grande, como se quería.

## 4. Cota finita con potencias de dos

El teorema `threshold_multiscale` prueba lo siguiente. Para $t=\lfloor\sqrt k\rfloor$ y un entero $L\ge1$ tal que $3\cdot2^L\le t$, ponemos

```math
H=2^L,\quad q=k+H,\quad B=\left\lceil\frac{32 k(t+2)}L\right\rceil,
\quad n=qB.
```

En $[1,n-1]$ toda elección de signos tiene una progresión de $k$ términos con $S^2>k$. Aquí usamos $q=k+H$, una unidad más que en la primera demostración, y $H$ se elige de otra forma. Con el máximo $L$ admisible, $L=\log k/(2\log 2)+O(1)$. Así se deduce

```math
N(k,\sqrt k)\le(64\log 2+o(1))\,k^{5/2}/\log k.
```

Lean verifica la desigualdad finita para todos los parámetros admisibles. La traducción a notación asintótica y la constante más pequeña de los apartados 1 a 3 son argumentos escritos.

### Esquema de la comprobación

Sea $A=T+2W_q$ y sea $G_{ij}=T+2B_{ij}$, con $G_{ii}=A$ y extensión simétrica. La [descomposición por intervalos](../formal/Erdos176/GeneralPairs.lean) produce para $i\ne j$

```math
0\le kG_{ij}\le P:=2A+2k^3\Delta,
\qquad \Delta=T-((n-q)^3-(n-q))/6.
```

La suma exacta da $2A>BT$ y además $B\Delta\le3T$. De $8H\le k$ y $48Hk^2\le B^2$ se deduce $2hP\le kA$ para $1\le h\le H$. La segunda condición se sigue de $L^2\le2H$ y $LB\ge96kH$. Al [expandir la variación](../formal/Erdos176/Jump.lean) $E_h=\sum w_qD_h^2$, se obtiene $k E_h\ge hkA-h^2P$. En particular $2E_h\ge h A$.

Para una función $g$ de la distancia definimos

```math
\mathcal D g=\sum_{j=0}^{L-1}2^{L-1-j} g(2^j).
```

La [suma diádica](../formal/Erdos176/Dyadic.lean) cumple $2\mathcal D(h)=LH$ para la identidad $h\mapsto h$. Para $r\ge0$, se tiene $\mathcal D(\min(4h^2,r^2))\le4Hr$. En efecto, por inducción en $L$ se obtienen simultáneamente la cota $2H^2$ y, para $r\le H$, la cota $4Hr-r^2$. Esta vez usamos $r=t-|S|$, de modo que $tr\le k-S^2$.

[Asignando cada término](../formal/Erdos176/Charge.lean) a sus dos ventanas y [sumando por escalas](../formal/Erdos176/Scale.lean) obtenemos

```math
4\mathcal D E\ge L H A,\qquad
t\mathcal D E\le4Hk(k-1)T.
```

En consecuencia $LtA\le16k(k-1)T$, en contradicción con $2A>BT$ y $LtB\ge32k(k-1)$. La [comprobación de las longitudes](../formal/Erdos176/Length.lean) usa solo aritmética entera. Para valores modestos de $k$ suele convenir la [cota sin logaritmo](raiz.md), que tiene una constante menor.
