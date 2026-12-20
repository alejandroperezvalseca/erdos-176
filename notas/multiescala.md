# Una mejora logarítmica al comparar varios desplazamientos

**Borrador matemático.** Este refinamiento va más allá de la parte formalizada. Se apoya en la identidad de cuadrados del [segundo momento](cotas.md). No se afirma que la mejora sea inédita.

Para $k\to\infty$ se obtiene

$$
N(k,\sqrt k)\le (8+o(1))\,\frac{k^{5/2}}{\log k}.
$$

Usaremos $R=\sqrt k$, $n=N+1$, $T=(n^3-n)/6$,
$w_q(a,d)=a(n-a-qd)$ y $W_q=\sum_{a,d}w_q(a,d)$, donde se suman $a,d\ge1$ con $a+qd<n$. El índice $q$ es el número de pasos. Escribimos $S(a,d)$ para la suma de $k$ signos. Suponemos $|S|\le R$ en todas las progresiones de longitud $k$. De la nota base tenemos

$$
\sum_{a,d} w_{k-1}(a,d)\big(k-S(a,d)^2\big)\le k(k-1)T/2,
\qquad \frac{W_q}T\ge \frac{n-1/n}{4q}-\frac12. \tag{1}
$$

Fijamos $C>0$ independiente de $k$ y tomamos $N=\lceil C k^{5/2}/\log k\rceil$. Demostraremos que la existencia de tales signos implica $C\le 8+o(1)$. Todas las estimaciones que siguen son uniformes para los índices indicados, con constantes que pueden depender de $C$.

## 1. Correlaciones entre dos posiciones distintas

Sea $H=\lfloor R/\log k\rfloor$, $q=k+H-1$ y $0\le i<j\le q$. Definimos

$$
B_{ij}=\sum_{a,d}w_q(a,d)f(a+id)f(a+jd).
$$

Usamos la misma descomposición que en el lema de pares de la nota base, ahora con $q+1$ posiciones. En cada clase módulo $j-i$, aparecen intervalos de $m$ puntos de esa clase, coeficientes no negativos $c$ y sumas de signos $Z$ en esos intervalos. Se tienen las identidades

$$
\sum c Z^2=T+2B_{ij},\qquad \sum c m^2=T+2W_q,
\qquad \sum c=T-\frac{(n-q)^3-(n-q)}6.
$$

La primera es la descomposición del lema, y la segunda su aplicación a la función constante uno. Para la tercera, se suma la diagonal de la matriz y se resta la suma de las entradas inmediatamente encima de ella, dentro de cada clase. Cada intervalo de $m$ puntos contribuye $m-(m-1)=1$ veces su coeficiente. La superdiagonal corresponde al paso $d=1$, de peso total $((n-q)^3-(n-q))/6$. En particular $\sum c\le 3qT/n$ cuando $1\le q<n$, por expansión.

Partimos el intervalo de cada clase en bloques de $k$ términos y un posible resto. Los bloques completos tienen paso $j-i$, de modo que $|Z|\le m/R+k$. En consecuencia,

$$
0\le T+2B_{ij}\le\frac2k(T+2W_q)+\frac{6k^2q}n T .
$$

Como $T/W_q=O(q/n)$ por (1), resulta

$$
\max_{i<j}|B_{ij}|/W_q=O((\log k)^2/k).
\tag{2}
$$

## 2. Variación vista a varias escalas

Para $1\le h\le H$ sea $D_h(a,d)=S(a+hd,d)-S(a,d)$, con el dominio común $a+qd<n$. Al cancelar los términos compartidos quedan exactamente $2h$ posiciones con coeficiente $1$ o $-1$. Al elevar al cuadrado y aplicar (2),

$$
\sum_{a,d}w_q D_h^2
\ge W_q\left(2h-O\left(h^2 (\log k)^2/k\right)\right).
$$

Al dividir por $h^2$ y sumar,

$$
\mathcal E:=\sum_{h=1}^H h^{-2}\sum_{a,d}w_q D_h^2
\ge W_q\big(2\log H-O(1)-O(H(\log k)^2/k)\big)
\ge (1-o(1))W_q\log k. \tag{3}
$$

## 3. Cargar la variación al déficit de cada ventana

Para $|x|\le R$ definimos $r(x)=R-|x|$. Dos sumas consecutivas a distancia $h$ cumplen $|x-y|\le 2h$. Para $h\le H\le R/3$,

$$
(x-y)^2\le \min(4h^2,r(x)^2)+\min(4h^2,r(y)^2).
$$

Si tienen el mismo signo, la diferencia absoluta está acotada por el mayor de los dos valores de $r$. Si tienen signos opuestos, $r(x)+r(y)\ge2R-2h\ge4h$, así que uno de ellos vale al menos $2h$.

Cargamos el primer mínimo a la ventana inicial y el segundo a la final. Ambas ventanas tienen peso propio $w_{k-1}$ al menos $w_q$ porque están contenidas en la progresión de $q+1$ puntos. Para $h$ fijo, la traslación de inicios $a\mapsto a+hd$ es inyectiva al conservar $d$. Así

$$
\mathcal E\le 2\sum_{a,d} w_{k-1}(a,d) F_H(r(S(a,d))),
\qquad F_H(r)=\sum_{h=1}^H \min(4,r^2/h^2).
$$

Tenemos $F_H(r)\le4\min(H,r)$, pues la integral en $(0,\infty)$ de la función decreciente $u\mapsto\min(4,r^2/u^2)$ es $4r$. Como $r(2R-r)$ crece en $[0,R]$,

$$
\min(H,r)\le \frac{r(2R-r)}{2R-H}.
$$

Esta última desigualdad se comprueba por separado para $r\le H$ y $r\ge H$. Aplicando (1),

$$
\mathcal E\le\frac{8}{2R-H}\sum_{a,d} w_{k-1}(k-S^2)
\le\frac{4k(k-1)}{2R-H}T=(2+o(1))k^{3/2}T. \tag{4}
$$

Por (1) y (3), $\mathcal E\ge(C/4-o(1)) k^{3/2}T$. Comparar con (4) da $C\le8+o(1)$. Fijando cualquier $C>8$ obtenemos una contradicción para todo $k$ suficientemente grande, como se quería.
