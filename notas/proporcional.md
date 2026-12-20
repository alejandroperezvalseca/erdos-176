# Por qué no hay cota exponencial para un umbral proporcional

**Procedencia.** Esta parte adapta la [construcción de escalas emparejadas de la colección de Cinna Davis](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-176-proportional/PAIRED-SCALES.md), fechada el 12 de diciembre de 2026 y atribuida allí a OpenAI Codex. La fuente la presenta sin revisión externa. Aquí verificamos el argumento matemático de longitud fija usando una cuenta finita explícita, y dejamos variar el umbral. Esta parte no está verificada en Lean.

## Resultado cuantitativo

Sean $k\ge 10$, $2\le h\le k$ enteros, $Q=k^{\lfloor h^2/2\rfloor}$ y $M=Q^h$. Si

```math
\ell^2/(4k) > 800 h^2\log k+\log 2, \qquad \ell>0, \qquad (1)
```

entonces $N(k,\ell)>M$. Todos los logaritmos son naturales. El resultado solo afirma la existencia de una coloración de $[1,M]$.

En particular, para cualquier $0<c<1$ fijo y $k$ suficientemente grande se puede tomar $h=\lfloor c\sqrt{k/\log k}/100\rfloor$ con $\ell=ck$. Se tiene $\log M\asymp_c k^{3/2}/\sqrt{\log k}$, y por tanto $N(k,ck)^{1/k}\to\infty$. Esto también refuta la versión universal que solo pide la cota para proporciones estrictamente entre cero y uno.

Más en general, si $\ell/\sqrt{k\log k}\to\infty$ con $\ell\le k$, tomando $h=\lfloor\ell/(100\sqrt{k\log k})\rfloor$ se deduce

```math
\log N(k,\ell)\gg \frac{\ell^3}{k^{3/2}\sqrt{\log k}}.
```

Así, tampoco cabe una cota $C^k$ si $\ell/(k^{5/6}(\log k)^{1/6})\to\infty$.

## Construcción

Trabajamos con $h$ coordenadas de base $Q$. Para $u\in[1,M]$ y $j\ge0$ definimos

```math
y_j(u)=\left(\{ k^j u/Q^r\}\right)_{1\le r\le h},\qquad
U=k^8,\qquad [t]_U=\lfloor U\{t\}\rfloor.
```

Usaremos los conjuntos de índices $`J=\{0,\ldots,h-1\}`$ y $`E=J\cup\{h,2h,\ldots,h^2\}`$. La etiqueta de $u$ contiene los dígitos $[y_j(u)_r]_U$ para $j\in J$ y todas las coordenadas, más los dígitos

```math
[k^{e-j}\|y_j(u)\|_2^2]_U\quad(j\in J,\ e\in E,\ e\ge j).
```

Asignaremos un signo aleatorio independiente a cada etiqueta. Se necesitan dos propiedades.

### Una etiqueta no puede ocupar tres puestos de una misma progresión

Supongamos que en $u_t=a+dt$, $0\le t<k$, la etiqueta coincide en los índices $b<c<g$. Escribimos $v_t=y_0(u_t)$. Al aplicar a estos vectores los coeficientes $(g-c,-(g-b),c-b)$ se obtiene un vector entero, porque antes de tomar partes fraccionarias su combinación era cero. Sus coordenadas tienen módulo menor que $2k/U$ por la coincidencia de dígitos, luego es el vector cero. Los tres vectores se ajustan a una recta en función de $t$, de pendiente $w$.

Como $0<u_c-u_b<M=Q^h$, existe un primer $r\le h$ para el que $Q^r$ no divide esa diferencia. La distancia de $(u_c-u_b)/Q^r$ al entero más próximo es al menos $1/Q$. Por tanto

```math
\frac{1}{kQ}\le\|w\|_2\le \frac{\sqrt h}{U}.
```

El primer entero $s\ge0$ con $`k^s\|w\|_2^2\ge k^{-5}`$ existe y cumple $1\le s\le h^2$, pues $Q^2\le k^{h^2}$. Además $`k^s\|w\|_2^2<k^{-4}`$. Si $s<h$ tomamos $(j,e)=(0,s)$ y en otro caso usamos el resto $j$ al dividir $s$ por $h$, con $e=s-j$. Siempre $j\le e$. Así $`k^j\|w\|_2<k^{-2}`$.

Las diferencias de los tres vectores $y_j$ coinciden módulo uno con las de los $k^j v_t$. En ambos casos las coordenadas de las diferencias tienen módulo menor que $1/2$, por la etiqueta y por $`k\,k^j\|w\|_2<1/k`$. Por tanto son iguales en los reales. En los tres puestos, $`k^{e-j}\|y_j\|_2^2`$ coincide con una cuadrática de coeficiente principal $`k^s\|w\|_2^2`$. La misma combinación entera de antes da

```math
(c-b)(g-c)(g-b)\, k^s\|w\|_2^2\in [k^{-5},1/k).
```

La coincidencia del dígito cuadrático obligaría a que este número estuviera a menos de $2k/U$ de un entero. Es imposible.

### Hay pocas sucesiones de etiquetas

Usaremos que $S$ comparaciones afines en $r$ parámetros reales generan a lo sumo $(S+1)^{2r}$ patrones con igualdad incluida. Para patrones estrictos, añadir un hiperplano subdivide como máximo tantas regiones como las inducidas sobre ese hiperplano. Por inducción el número está acotado por $\sum_{j=0}^r\binom Sj\le(S+1)^r$. Para incluir igualdades basta elegir hasta $r$ ecuaciones que recorten el subespacio afín común de todas las igualdades del patrón y contar las regiones estrictas restantes dentro de él. Esto cuesta otro factor a lo sumo $(S+1)^r$.

Para $j\in J$ ponemos $L_{t,j}=y_j(a)+t y_j(d)$, $m_{t,j}=\lfloor L_{t,j}\rfloor$ coordenada a coordenada, de modo que $y_j(u_t)=L_{t,j}-m_{t,j}$. Usamos las mismas fórmulas para índices de $E$ fuera de $J$. En todos los casos $0\le L_{t,j,r}<k$. Con $2h^2$ parámetros para $j\in J$ y a lo sumo $h^2 k(kU+1)$ comparaciones con múltiplos de $1/U$, fijamos los dígitos de coordenadas y los vectores enteros $m_{t,j}$ para esos índices. El número de patrones es a lo sumo $k^{56h^2}$, ya que el número de comparaciones más uno es a lo sumo $k^{14}$.

Fijado uno de estos patrones, los dígitos cuadráticos se calculan a partir de la congruencia

```math
k^{e-j}\|y_j(u_t)\|_2^2
\equiv P_{j,e}(t)-2 m_{t,j}\cdot L_{t,e} \pmod{1}.
```

Aquí $P_{j,e}$ se obtiene de $`k^{e-j}\|L_{t,j}\|_2^2`$ tomando la parte fraccionaria de cada uno de sus tres coeficientes. La identidad sale al expandir el cuadrado, pues $k^{e-j}L_{t,j}-L_{t,e}$ es entero por coordenadas y $t$ es entero. El dato que permite la cuenta es que $L_{t,e}$ sirve a todos los índices $j$ que comparten $e$.

Basta admitir $3|J||E|+2h|E|=10h^2$ parámetros independientes. Las expresiones son afines en ellos porque $m_{t,j}$ ya está fijado. Su módulo es menor que $4k^3$, de modo que para todos los puestos y pares bastan $2h^2 k (8k^3 U+1)$ comparaciones. Esta cantidad más uno es menor que $k^{17}$. El segundo recuento aporta a lo sumo $k^{340h^2}$ posibilidades. En total hay menos de $k^{800h^2}$ palabras de etiquetas.

## Elección de los signos

En una palabra las multiplicidades $m$ suman $k$ y no exceden dos, luego $\sum m^2\le2k$. La suma $X$ de signos tiene $\mathbb E e^{tX}=\prod_m\cosh(tm)\le e^{kt^2}$, donde el producto recorre las etiquetas presentes con su multiplicidad. La desigualdad se obtiene comparando las series de $\cosh x$ y $e^{x^2/2}$. Aplicando Markov con $t=\ell/(2k)$ a ambos signos de $X$ resulta $\Pr(|X|\ge\ell)\le2e^{-\ell^2/(4k)}$. Al sumar sobre las palabras, (1) hace que la probabilidad total sea menor que uno. Existe la coloración buscada.
