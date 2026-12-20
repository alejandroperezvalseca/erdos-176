# Una constante inferior a dos para el umbral 2

**Resultado verificado en Lean.** Ponemos $C=39/20$. Para todo entero $k\ge 2$, con $q=k-1$, se obtiene

```math
\boxed{N(k,2)\le \lceil C q^2\rceil+6q+1.}
```

Esto reduce el coeficiente principal de $2$ a $1{,}95$. La [cota anterior](cotas.md) usa que varias formas cuadráticas son no negativas. La mejora consiste en acotar su suma por abajo mediante un segundo uso del mismo método sobre progresiones más cortas. Este argumento no determina la constante óptima.

## 1. La cantidad que debe ser pequeña

Tomemos $n=\lceil C q^2\rceil+6q+2$ y signos $f$ en $[1,n-1]$. Escribimos

```math
T(b)=(b^3-b)/6,\quad w_q(a,d)=a(n-a-qd),\quad
W_q=\sum_{a,d} w_q(a,d),
```

donde los pares son enteros positivos con $a+qd<n$. Para $0\le i<j\le q$, sean

```math
G_{ij}=T(n)+2\sum_{a,d}w_q(a,d)f(a+id)f(a+jd),\qquad
S=\sum_{i < j}G_{ij}.
```

Por el [lema de pares](cotas.md) cada $G_{ij}$ es no negativo. Si se evita el umbral, cada suma de $k$ términos tiene cuadrado a lo sumo uno. Desarrollando y usando la cota por trapecios $4qW_q\ge(n-1/n-2q)T(n)$ se obtiene

```math
0\le S\le \tfrac12 q(q+1)T(n)-qW_q
<\tfrac14 T(n)(q^2/20-2q).
\qquad (1)
```

Se sigue que $q>40$. Para estos $q$ tenemos $n\le Cq^2(1+4/q)$. Puesto que $(1+4/q)^3(1-40/q)\le 1-28/q$, resulta

```math
S<\frac{C^3 q^8}{480}(1-28/q).\qquad (2)
```

## 2. Qué cuadrados aportan los intervalos

Fijemos $r=j-i\ge1$. La [descomposición por diferencias mixtas](cotas.md) escribe $G_{ij}$ como suma no negativa de cuadrados sobre intervalos en clases de residuos módulo $r$. Un intervalo de $d+1$ puntos, primero $x$, tiene suma

```math
Z_d(x,r)=\sum_{l=0}^d f(x+lr).
```

Si se cumplen $x-id\ge2q$ y $n-x-(q-i)d\ge2q$, su coeficiente es exactamente

```math
c_i= j(q-i)+i(q-j)=qr+2i(q-r-i).
```

En efecto, al extender el intervalo un punto a la izquierda, los factores del peso bajan en $j$ y $q-j$. Al extenderlo por la derecha bajan en $i$ y $q-i$. Hay margen para ambas extensiones sin truncar los factores. La diferencia mixta del producto da la fórmula. Descartamos los demás coeficientes usando su no negatividad.

Sea $D=\lfloor2q/3\rfloor$. Para $1\le d\le D$ escribimos

```math
t=d/q,\quad A=3q+\lceil3d^2/10\rceil,\quad B=n-2A,\quad
b(t)=C-3t^2/5,\qquad \beta=qd/B.
```

Entonces $B\ge b(t)q^2\ge(101/60)q^2$, $B\le Cq^2+3$ y $\beta\le40/101<2/5$.

**Lema de cobertura.** Fijemos $1\le r\le q$ y una progresión con $x=A+u$, $u\ge1$ y $v=B-u-dr\ge1$. Sumando sobre $i$ con $j=i+r$, el coeficiente de $Z_d(x,r)^2$ en $S$ es al menos

```math
\frac{q^2(q-r)}3\cdot\frac{4uv}{B^2}.\qquad (3)
```

**Prueba.** Escribamos $h=q-r$. El caso $h=0$ es inmediato. Se admiten todos los $0\le i\le h$ para los que

```math
id\le x-2q,\qquad (h-i)d\le n-x-rd-2q.
```

Como $n-4q\ge2qd$, al menos uno de los lados derechos es $\ge hd$. Por simetría de $c_i=c_{h-i}$ podemos suponer que es el segundo. Una reflexión intercambia $u$ y $v$.

Tomemos $z=\min(1,(x-3q)/(qd))$ y $l=\lceil hz\rceil$. Como $d\le q$, se tiene $ld\le x-3q+d\le x-2q$. Por tanto se incluye el prefijo $0\le i\le l$. La suma exacta satisface

```math
\sum_{i=0}^l c_i = qr l+h l^2-2l^3/3+qr+l(h-l)-l/3
\ge qr h z + h^3(z^2-2z^3/3).
```

En la desigualdad usamos $qr\ge l/3$ y que $s\mapsto qrs+hs^2-2s^3/3$ es creciente para $0\le s\le h$. Dado que $3qr+h^2\ge q^2$, el último lado es al menos

```math
\frac{q^2 h}{3}\min(z,3z^2-2z^3).
```

Si $z=1$, basta $4uv\le B^2$. En otro caso, $\lambda=u/B$ cumple

```math
0\le\lambda\le\beta z-\frac{3d^2}{10B}\le\beta z-\beta^2/2,
```

por $B\ge5q^2/3$. Tenemos $4uv/B^2\le4\lambda(1-\lambda)$. Para $z\le1/2$, este valor no supera $4\lambda\le2z^2\le\min(z,3z^2-2z^3)$. Para $z\ge1/2$, el máximo permitido para $\lambda$ está acotado por $2z/5-2/25$ pues $\beta\le2/5$. La función $4\lambda(1-\lambda)$ es creciente hasta $1/2$ y

```math
z-4(2z/5-2/25)(1-2z/5+2/25)
=\frac{400z^2-535z+216}{625}>0.
```

Aquí $3z^2-2z^3\ge z$. Esto termina la prueba de (3).

## 3. Un segundo momento dentro del primero

Sea $S_d$ la contribución a $S$ de todos los intervalos de $d+1$ puntos en las descomposiciones de los $G_{ij}$. Por (3),

```math
S_d\ge\frac{4q^2}{3B^2}\sum_{u,r}(q-r)u(B-u-dr)Z_d(A+u,r)^2,
```

con $1\le r<q$ y $1\le u<B-dr$. El peso ahora tiene un tercer factor. El lema de pares sigue siendo válido porque $(q-r)_+$ es otra parte positiva de una función afín, creciente al recortar por la izquierda o por la derecha. Para dos puestos $i'<j'$ de la progresión corta, en la clase módulo $j'-i'$ el paso $r$ es la distancia entre sus dos índices dentro de la clase. Así se aplica exactamente la prueba de la sección 1 de [la nota base](cotas.md) a tres factores. En la diagonal el nuevo factor es $q$.

El peso total y la contribución diagonal son, respectivamente,

```math
U=\sum_{r=1}^{q-1}(q-r)T(B-dr),\qquad qT(B).
```

Desarrollando el cuadrado de la progresión corta como antes,

```math
S_d\ge\frac{4q^2}{3B^2}(d+1)\left(U-\frac{dq}2 T(B)\right).\qquad (4)
```

Sea $`I(\beta)=\int_0^1(1-y)(1-\beta y)^3\,dy=1/2-\beta/2+\beta^2/4-\beta^3/20`$. El integrando es convexo y no negativo en el intervalo. La regla de los trapecios y $\sum_{r=1}^{q-1}(q-r)(B-dr)\le Bq^2/2$ dan

```math
U\ge \frac{B^3q^2}{6}\left(I(\beta)-\frac1{2q}-\frac1{2B^2}\right).
```

Sustituimos en (4) usando $T(B)\le B^3/6$. Al sacar el factor $q^4(d+1)/9$, queda dentro del paréntesis la cota inferior

```math
B(1-t)-qd+\frac{(qd)^2}{B}(1/2-\beta/10)-B/q-1/B.
```

Tenemos $1/2-\beta/10\ge23/50$ y $B/q+1/B\le3q$. En $s\ge b(t)$, la función $s(1-t)+23t^2/(50s)$ es creciente, pues $1-t\ge1/3$ y $t/s\le2/5$. Sustituimos $s=B/q^2$ por $b(t)$ y después usamos $b(t)\le C$ en el denominador. Por tanto, con

```math
F(t)=(C-3t^2/5)(1-t)-t+\frac{23t^2}{50C}
```

se concluye

```math
S_d\ge \frac{q^6(d+1)}9\max(0,F(d/q)-3/q).\qquad (5)
```

La parte positiva está justificada por la no negatividad original de cada $S_d$.

## 4. Comparación de las dos cotas

$F$ es decreciente en $[0,2/3]$ y $F(0)=C$. Para $y$ de ese intervalo y $t=\lfloor qy\rfloor/q$,

```math
t\max(0,F(t)-3/q)\ge y(F(y)-3/q)-C/q.
```

Integramos por intervalos de longitud $1/q$. La parte correspondiente a $d=0$ es cero en el lado izquierdo y el último intervalo puede ser incompleto. Sumando (5) obtenemos

```math
\frac{9S}{q^8}\ge
\int_0^{2/3} yF(y)\,dy-\frac{2/3+2C/3}{q}
\ge\frac{22081}{157950}-\frac2q.
```

En cambio, (2) da

```math
\frac{9S}{q^8}<\frac{9C^3}{480}(1-28/q)
=\frac{177957}{1280000}(1-28/q).
```

Son incompatibles, pues $22081/157950>177957/1280000$ y $28\cdot177957/1280000>2$. Esto prueba la cota anunciada.

## 5. Versión entera de la demostración en Lean

El [teorema final](../formal/Erdos176.lean) se llama `threshold_two_improved`. Sus únicas hipótesis sobre los signos se refieren a los índices de $1$ a $\lceil 39q^2/20\rceil+6q+1$. La formalización reemplaza las dos integraciones por sumas de polinomios. No requiere evaluar certificados por ordenador.

La [cota superior](../formal/Erdos176/Boost/Budget.lean) usa $4qW_q\ge(n-1-2q)T(n)$ y da

```math
80 S\le(q^2-40q-20)T(n).
```

Esto excluye inmediatamente $q<40$. Para $q\ge40$ se usa $20n\le q(39q+156)$ para obtener

```math
3\,840\,000\,S\le q(q-40)\big(q(39q+156)\big)^3.
```

En la otra dirección, la [suma de un prefijo de coeficientes](../formal/Erdos176/Boost/Prefix.lean) prueba el [lema de cobertura](../formal/Erdos176/Boost/Cover.lean). La [reordenación de las sumas](../formal/Erdos176/Boost/Reindex.lean) garantiza que no se cuenta dos veces un mismo término. El [segundo momento con peso triangular](../formal/Erdos176/Boost/Triangles.lean) y la [suma exacta del peso](../formal/Erdos176/Boost/Total.lean) permiten sustituir (5) por la [desigualdad entera](../formal/Erdos176/Boost/Estimate.lean)

```math
7020 S_d\ge q^3 d\, P(q,d),\qquad
P(q,d)=1521q^3-2301q^2d-285qd^2+468d^3-2340q^2.
```

Aquí $P(q,d)/(780q^3)=F(d/q)-(d/q)^2/780-3/q$. Esta pequeña pérdida permite trabajar directamente con los redondeos. La [suma final](../formal/Erdos176/Boost/Aggregate.lean) telescopa los términos $60dP(q,d)$ y distingue los tres residuos de $q$ módulo 3 para evaluar el extremo $\lfloor 2q/3\rfloor$. Resulta

```math
14\,040\, S \ge q^3(217q^5-4000q^4).
```

Al eliminar $S$ entre ambas desigualdades, la cota inferior excede la superior. Tras multiplicar en cruz, la diferencia es

```math
q^4\big(441240q^4+7959485280q^3+359786344320q^2+
1545748738560q+2132067225600\big)>0.
```

Así se obtiene la misma contradicción para todo $k\ge2$.
