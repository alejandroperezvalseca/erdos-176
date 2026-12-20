# Una mejora para el umbral raíz de k

Demostración en papel, pendiente de revisión independiente. La parte de segundo momento se apoya en [las cotas ponderadas](cotas.md). El refinamiento de esta nota aún no está formalizado en Lean.

Para $k\ge 2$ resulta

$$
N(k,\sqrt k)\le
\left\lceil\frac{2k^2}{k-1}\left(k\sqrt k+k+\tfrac72\sqrt k\right)\right\rceil
=(2+o(1))k^{5/2}.
$$

## 1. Comparar ventanas consecutivas

Escribimos $n=N+1$, $T=(n-1)n(n+1)/6$, $w_j(a,d)=a(n-a-jd)$ y $W_j=\sum_{a,d}w_j(a,d)$, siempre con $a,d\ge1$ y $a+jd<n$. Sea $S(a,d)$ la suma de los $k$ signos de la progresión que comienza en $a$ con paso $d$.

Supongamos que todas las sumas tienen valor absoluto a lo sumo $\sqrt k$. Por el segundo momento de la nota base, los déficits $D(a,d)=k-S(a,d)^2\ge0$ satisfacen

$$
\sum_{a,d}w_{k-1}(a,d)D(a,d)\le \tfrac12 k(k-1)T.
$$

Para $a+kd<n$, las ventanas de inicios $a$ y $a+d$ difieren en sus dos extremos. Si $f(a)\ne f(a+kd)$, entonces $|S(a+d,d)-S(a,d)|=2$. Dos números de $[-\sqrt k,\sqrt k]$ separados por dos tienen suma de cuadrados a lo sumo $k+(\sqrt k-2)^2$, por convexidad. Luego sus déficits suman al menos $4(\sqrt k-1)$.

Sea $V$ la suma de $w_k(a,d)$ sobre los pares con extremos de distinto signo. El peso de cada par no supera el de ninguna de las dos ventanas por separado, y cada ventana interviene en a lo sumo dos pares. Así,

$$
4(\sqrt k-1)V\le2\sum_{a,d}w_{k-1}(a,d)D(a,d)\le k(k-1)T,
\qquad \frac{4V}{T}\le k(\sqrt k+1). \tag{1}
$$

## 2. Cuántos extremos de distinto signo hay

Recorremos todos los intervalos enteros no vacíos $I\subseteq[1,N]$ y todas las clases de residuos $r$ módulo $k$. En cada par $(I,r)$, sean $m$ el número de puntos de esa clase en $I$ y $z$ su suma de signos. Hay $(m^2-z^2)/4$ parejas de signos opuestos. Dos puntos $a<a+kd$ pertenecen a exactamente $a(n-a-kd)$ intervalos. Contando de dos formas se obtiene

$$
4V=\sum_{I,r}(m^2-z^2),\quad
\sum_{I,r}m=T,\quad \sum_{I,r}m^2=T+2W_k.
$$

Cada clase dentro de $I$ es una progresión de paso $k$. Al repartir sus puntos en bloques de $k$ y un resto, nuestra hipótesis da $|z|\le m/\sqrt k+k$. Hay $k(n-1)n/2$ pares $(I,r)$, contando también las clases vacías. Por tanto

$$
\frac{4V}{T}\ge
(1-1/k)(1+2W_k/T)-2\sqrt k-\frac{3k^3}{n+1}.
$$

La estimación por trapecios de la nota base, con paso de integración $k$, da $1+2W_k/T\ge(n-1/n)/(2k)$. Junto con (1),

$$
n-1/n\le\frac{2k^2}{k-1}
\left(k\sqrt k+k+2\sqrt k+\frac{3k^3}{n+1}\right).
$$

Para el $N$ del enunciado, $n>2k^{5/2}$ y el último sumando del paréntesis es menor que $3\sqrt k/2$. El lado derecho es entonces menor que $N$, mientras que $n-1/n>N$. La contradicción demuestra incluso la existencia de una suma de valor absoluto estrictamente mayor que $\sqrt k$.
