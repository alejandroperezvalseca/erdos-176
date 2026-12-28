# Dos cotas para el problema 176 de Erdős

Versión de trabajo, 20 de diciembre de 2026. Argumento matemático independiente de las búsquedas SAT.

**Antecedente directo.** La [nota del 4 de diciembre de 2026 de 73is37backwards](https://github.com/73is37backwards/loose-ends/blob/main/problems/erdos_0176/gram_carry_rank.md) ya contiene el mismo peso, el lema (2) y el segundo momento (3). Su demostración usa intersecciones de rectángulos. La descomposición por intervalos de esta nota permite además controlar las correlaciones por arriba, como se hace en [la prueba con varios desplazamientos](multiescala.md). El antecedente da $2k^2+2k-4$ para el umbral dos con $k$ impar y orden cúbico para la raíz exacta. La [cota cuadrática en Lean de thpvz1437](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy) para una fracción fija de la raíz también es relevante. El límite en el que esa fracción llega a uno exige una estimación adicional.

## Resultado

Sea $k\ge 2$ y sean $f(1),\ldots,f(N)$ signos. Consideramos progresiones de longitud $k$ y paso entero **positivo**, con todos los términos en $[1,N]$. Sea $N(k,\ell)$ la mínima longitud que obliga a una de esas progresiones a tener una suma de valor absoluto al menos $\ell$ para toda elección de signos.

Pongamos $q=k-1$. Para cualquier entero $b\ge 0$ con $b^2<k$, hay una progresión cuya suma tiene valor absoluto **mayor** que $b$ si

```math
N\ge 2q+\frac{2kq^2}{k-b^2}. \qquad (1)
```

En particular,

- si $k$ es impar y $k\ge3$, $N(k,2)\le 2(k^2-1)$, tomando $b=1$,
- si $k$ es par, $N(k,2)\le 2k(k-1)$, tomando $b=0$ y usando paridad. Aquí ya se conoce el valor exacto por Spencer,
- $N(k,\sqrt{k})\le 2(k-1)+2k(k-1)^2$, tomando $b=\lceil\sqrt{k}\rceil-1$ y observando que $k-b^2\ge 1$.

Estas cotas implican respuestas afirmativas a las dos preguntas exponenciales con umbral 2 y raíz de k, respectivamente. El argumento no cubre el régimen de umbral proporcional a k.

## 1. Ponderación y suma de pares

Para un inicio $a\ge1$ y un paso $d\ge1$ con $a+qd\le N$, definimos

```math
S(a,d)=\sum_{j=0}^q f(a+jd),\qquad w(a,d)=a(N+1-a-qd).
```

El peso es el producto de las distancias de los extremos de la progresión a $0$ y $N+1$. Sean

```math
T(t)=t(t+1)(t+2)/6,\quad W=\sum_{a,d}w(a,d)=\sum_{d\ge 1} T((N-qd)_+),
```

donde $z_+=\max(z,0)$. Esto usa $\sum_{a=1}^t a(t+1-a)=T(t)$ para enteros $t\ge0$.

**Lema.** Para $0\le i<j\le q$,

```math
2\sum_{a,d} w(a,d) f(a+id)f(a+jd)\ge -T(N). \qquad (2)
```

**Demostración.** Sea $r=j-i$. En cada clase de residuos módulo $r$, para $1\le x\le y\le N$ de esa clase, definimos

```math
K(x,y)=\left(x-\frac{i}{r}(y-x)\right)_+
\left(N+1-y-\frac{q-j}{r}(y-x)\right)_+.
```

Para $x<y$ el paso solo puede ser $d=(y-x)/r$. El primer factor recupera el inicio truncado, y el segundo la distancia truncada del final a $N+1$. Por tanto, si $K(x,y)>0$, el par determina exactamente una progresión válida con $x,y$ en los lugares $i,j$, y entonces $K(x,y)=w(a,d)$. En la diagonal $K(x,x)=x(N+1-x)$. Completamos por simetría y ponemos cero entre clases distintas.

Mostramos que $K$ es semidefinida positiva. Ordenemos una clase como $x_1<\cdots<x_m$ y escribamos $F(u,v)=K(x_u,x_v)$ para $u\le v$. Usamos $F(0,v)=F(u,m+1)=0$. Para $1\le u\le v\le m$ sean

```math
c_{uv}=F(u,v)-F(u-1,v)-F(u,v+1)+F(u-1,v+1).
```

Cada factor de $F$ es una parte positiva de una función afín no decreciente en $u$ y no creciente en $v$, pues los $x_u$ están igualmente espaciados. En las cuatro esquinas de esta diferencia, avanzar $u$ y retroceder $v$ aumentan el argumento afín en cantidades no negativas $h,l$. La convexidad de la parte positiva da

```math
(t+h+l)_+-(t+h)_+-(t+l)_++t_+\ge0.
```

La propiedad se conserva al multiplicar dos factores no negativos con estos incrementos. En efecto, en un cuadrado de índices cada factor se escribe como $A+B s+C t+D st$ para $`s,t\in\{0,1\}`$ que indican ambos avances, con todos los coeficientes no negativos. Al multiplicar y usar $s^2=s$, $t^2=t$, el coeficiente de $st$ sigue siendo no negativo. Así $c_{uv}\ge0$ en el interior. En los bordes $u=1$ o $v=m$ basta la monotonía y, en la esquina, la no negatividad.

Por telescopado $`F(s,t)=\sum_{u\le s,\,v\ge t}c_{uv}`$ para $s\le t$. La contribución de la clase a la forma cuadrática de $K$ es

```math
\sum_{1\le u\le v\le m}c_{uv}\left(\sum_{s=u}^v f(x_s)\right)^2\ge0.
```

Sumando las clases, la diagonal aporta $T(N)$ y los términos fuera de la diagonal dan el lado izquierdo de (2). Esto demuestra el lema.

## 2. Segundo momento

Desarrollamos los cuadrados y aplicamos (2) a cada uno de los $kq/2$ pares. Obtenemos

```math
\sum_{a,d} w(a,d) S(a,d)^2\ge kW-\frac{kq}{2}T(N). \qquad (3)
```

Si todas las sumas tienen valor absoluto a lo sumo $b$, entonces

```math
\frac{W}{T(N)}\le\frac{kq}{2(k-b^2)}. \qquad (4)
```

## 3. Estimación del peso total

La función $s\mapsto T((N-qs)_+)$ es convexa para $s\ge0$, porque $T$ es convexa y creciente en $[0,\infty)$. Integramos en intervalos unitarios, acotando cada integral por el área del trapecio de los extremos.

```math
W+\tfrac12 T(N)\ge \frac1q\int_0^N T(t)\,dt
=\frac{N^2(N+2)^2}{24q}.
```

Como $N(N+2)/(N+1)>N$ para $N>0$, se sigue que

```math
\frac W{T(N)}\ge \frac{N(N+2)}{4q(N+1)}-\frac12
>\frac N{4q}-\frac12.
```

Junto con (4), esto obliga a $N<2q+2kq^2/(k-b^2)$, lo cual demuestra (1).

## 4. Una posición menos con el peso exacto

Para $q\ge2$ y $N=qR-1$, con $R\ge1$ entero, la suma finita de los polinomios cúbicos $T(qr-1)$ para $1\le r<R$ da exactamente

```math
6\big(4W-(R-2)T(N)\big)=qR^2(q^2-1)>0.
```

Así, si $2kq\le(k-b^2)(R-2)$, se contradice (4). Para $b=1$ y $R=2k+2$ resulta

```math
N(k,2)\le 2k^2-3\qquad(k\ge3).
```

Esta es la cota del teorema `threshold_two` en [Lean](../formal/Erdos176.lean). Para $k$ impar ahorra $2k-1$ posiciones respecto a la nota de diciembre. Las cotas más ajustadas para el caso par y para valores concretos de $k$ siguen siendo relevantes.

## 5. Orden de magnitud

Para primos impares $p$, la construcción de [la nota inicial](../barrido.md) funciona con $p$ en lugar de 19. En $p(p-1)+1$ posiciones, la primera columna módulo $p$ alterna verticalmente y las otras $p-1$ son constantes, con la mitad de cada signo. Un paso menor que $p$ visita cada columna una vez. El único paso $p$ posible visita la primera columna y los pasos mayores no caben. Luego

```math
p(p-1)+2\le N(p,2)\le 2p^2-3.
```

La desigualdad inferior es conocida y también figura en [el trabajo de diciembre](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_0176/paper.tex). El teorema [`Erdos176.prime_lower`](../formal/Erdos176/PrimeLower.lean) la demuestra simbólicamente para todo primo $p\ge3$ con el mismo ejemplo usado en los certificados.

Por tanto el orden cuadrático es óptimo en los primos impares. Las pruebas para [19](certificado.md) y [23](veintitres.md) alcanzan la cota inferior en esos dos casos. La [versión con un segundo momento adicional](constante.md) mejora el coeficiente principal para $k$ grande. La [construcción periódica para 31](mersenne.md) muestra que la igualdad con la cota inferior falla incluso para algunos primos $p\ge11$.

## Antecedentes consultados

- [Enunciado y referencias de Thomas F. Bloom](https://www.erdosproblems.com/176) y [discusión](https://www.erdosproblems.com/forum/discuss/176).
- Kenta Kitamura, desarrollos en Lean para [umbral dos](https://github.com/KitaKen1/erdos176-nk2-polynomial-bound-lean) y [umbral raíz de k](https://github.com/KitaKen1/erdos176-nksqrtk-polynomial-bound-lean), con cotas de órdenes cúbico y quíntico. Son referencias para comparar. Esta demostración no presupone esos resultados.
- La [propuesta para el umbral proporcional](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-176-proportional) se analiza por separado.
