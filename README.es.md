# Erdős 176 · Discrepancia de progresiones de longitud fija

**[Artículo completo en inglés (PDF)](output/pdf/goss-square-bound.pdf)** · [English summary and proofs](RESULTS.md) · [Enunciado de Erdős y Graham](https://www.erdosproblems.com/176) · [Refutación autónoma en Lean](pruebas/Contraejemplo31.lean)

Investigación de Alejandro Perez-Valseca con OpenAI Codex. Codex desarrolló las demostraciones, el código, las formalizaciones y el texto bajo la dirección del autor.

Sea $N(k,\ell)$ la menor longitud que obliga a **toda** sucesión de signos a contener una progresión aritmética de $k$ posiciones y paso entero positivo cuya suma tiene valor absoluto al menos $\ell$.

El [ejemplo interactivo de las fichas](ejemplos/fichas.html) muestra el caso $N(3,2)=9$. Al abrirlo en un navegador se pueden cambiar los colores y comparar filas de ocho y nueve fichas. El propio ejemplo comprueba las 768 filas posibles entre ambas longitudes.

La [demostración de la conjetura de Goss](notes/square.md) da **$N(k,2)\le k^2$ para todo $k\ge2$**. Junto con la [construcción por bloques ya conocida](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/blob/v1.0.0/lean/Erdos176/Threshold.lean) establece $N(2^m-1,2)=(2^m-1)^2$ para todo $m\ge2$. Por ejemplo, $N(63,2)=3969$, $N(127,2)=16129$ y $N(255,2)=65025$.

Lean demuestra tanto [la cota para todas las longitudes](formal/Erdos176/Goss/Universal.lean) como [la igualdad para toda la familia de Mersenne](formal/Erdos176/Goss/Mersenne.lean). La [prueba a partir de 148](notes/sectors.md) y la igualdad a partir de $m=8$ usan los tres axiomas habituales de mathlib. Las [62 longitudes que requieren matrices en esta prueba](formal/Erdos176/Goss/FiniteSquare.lean) emplean también cálculo nativo. La [guía de verificación](notes/universal.md) detalla las dependencias y las instrucciones de compilación.

También están [demostrados en Lean los dos límites](formal/Erdos176/Goss/Asymptotics.lean). La constante $1$ es óptima porque se alcanza en longitudes arbitrariamente grandes. Además, $N(p,2)/p^2$ tiende a uno al recorrer los primos.

**El término lineal para primos.** En un conjunto de primos de densidad relativa uno, $N(p,2)=p^2-p+O(p^{99/100})$. La [demostración](notes/second-order.md) usa las columnas de dos tableros de anchos $k$ y $k+1$. El [teorema finito en Lean](formal/Erdos176/Linear/Bound.lean) da $N(k,2)\le k(k-1)+\lceil k/H\rceil$ si $H\ge10000$, $k\ge H^{100}$ es impar y $k+1$ tiene un divisor impar $3\le r\le H$. El [recuento de excepciones](notes/sieve.md) da a lo sumo $O(X/(\log X)^2)$ hasta $X$. [Lean comprueba la afirmación de densidad relativa](formal/Erdos176/Sieve/Primes.lean). El término constante sigue abierto.

El [teorema de estabilidad](notes/stability.md) da $N(k,2)\le k^2+\lfloor5\sqrt k\rfloor$ y demuestra la cota de Goss cuando $k+1$ tiene un divisor impar $r>1$ con $100r^2\le k$. La proporción de longitudes que cumplen esta condición tiende a uno, incluso entre las impares.

El [argumento de las columnas entrelazadas](notes/odd.md) da siete umbrales más bajos. Por ejemplo, si $3\mid k+1$ basta con $k\ge292$.

## 31 es la primera excepción a la fórmula para primos desde 11

La [conjetura del foro](https://www.erdosproblems.com/forum/thread/176#post-8414) predice $N(p,2)=p(p-1)+2$ para todo primo $p\ge11$. Para $p=31$ predice 932 y **el valor exacto es 961**.

La refutación cabe en un párrafo. Repetimos treinta veces un bloque de 16 signos positivos y 16 negativos. En las 960 posiciones solo caben progresiones de 31 términos con paso $1\le d\le31$. Al añadirles un término auxiliar en la sucesión periódica infinita, sus 32 términos recorren ciclos completos módulo 32. Cada ciclo contiene, con la misma multiplicidad, cada residuo que visita y su opuesto a distancia 16, pues $\gcd(d,32)$ divide a 16. Los signos se cancelan. Al retirar el término auxiliar la suma es $1$ o $-1$. Esto ya prueba que 932 posiciones no bastan.

La [construcción por bloques](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/blob/v1.0.0/lean/Erdos176/Stripes.lean) y la [cota inferior para toda la familia](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/blob/v1.0.0/lean/Erdos176/Threshold.lean) ya figuraban en [*Quadratic Bounds for Fixed-Length Arithmetic Progression Discrepancy*, v1.0.0](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/tree/v1.0.0) el 12 de diciembre de 2026. Aquí [aplicamos a la fórmula del foro](notas/mersenne.md) el resultado [formalizado también en este repositorio](formal/Erdos176/Mersenne.lean) de que $N(k,2)\ge k^2$ para todo $k=2^m-1$ con $m\ge2$. Por tanto la fórmula falla en cada primo de Mersenne del rango. Para 31, el [certificado de la cota superior](notas/treintayuno.md) demuestra además que una posición más basta siempre.

## Alcance de los resultados generales

- La [cota inferior conocida](notas/cotas.md) $N(p,2)\ge p(p-1)+2$ vale para todos los primos impares. Su [prueba en Lean](formal/Erdos176/PrimeLower.lean) usa la primalidad para demostrar que todo paso menor que $p$ visita cada columna exactamente una vez.
- La [clasificación de periodos cortos](notas/periodos.md) demuestra que, para $k\ge7$ impar y $N=k(k-1)+2$, un contraejemplo de periodo $T\le2k$ existe si y solo si $k+1$ es potencia de dos. En ese caso $T=k+1$ y la segunda mitad del patrón es la primera con signo invertido. Esta [equivalencia](formal/Erdos176/Period/Classification.lean) está formalizada también [para intervalos finitos](formal/Erdos176/Period/Finite.lean).
- Queda abierta en este trabajo la posibilidad de contraejemplos de periodo mayor para primos que no sean de Mersenne. La construcción por sí sola tampoco determina el valor exacto para todos los primos de Mersenne.

## Valores exactos y minimalidad

En cada fila se comprueba un ejemplo en $N-1$ posiciones y la imposibilidad en $N$. El recuento incluye todas las progresiones de paso positivo del intervalo correspondiente. El primer valor que contradice la fórmula en el rango propuesto es 31.

| $p$ | Predicción | $N(p,2)$ | Progresiones en $N-1$ y $N$ | Pesos enteros | Lean |
|---:|---:|---:|---:|:---|:---|
| 11 | 112 | 112 | 561 y 572 | [112](resultados/cota11paridad.txt) | [exact11](formal/Erdos176/SmallPrimes.lean) |
| 13 | 158 | 158 | 949 y 962 | [158](resultados/cota13paridad.txt) | [exact13](formal/Erdos176/SmallPrimes.lean) |
| 17 | 274 | 274 | 2193 y 2210 | [274](resultados/cota17paridad.txt) | [exact17](formal/Erdos176/SmallPrimes.lean) |
| 19 | 344 | [344](notas/certificado.md) | 3097 y 3116 | [344](resultados/cota19paridad.txt) | [exact19](formal/Erdos176/Nineteen.lean) |
| 23 | 508 | [508](notas/veintitres.md) | 5589 y 5612 | [508](resultados/cota23paridad.txt) | [exact23](formal/Erdos176/TwentyThree.lean) |
| 29 | 814 | [814](notas/veintinueve.md) | 11 397 y 11 426 | [814](resultados/cota29paridad.txt) | [exact29](formal/Erdos176/Initial.lean) |
| **31** | **932** | **[961](notas/treintayuno.md)** | 14 880 y 14 912 | [961](resultados/cota31.txt) | [exact31](formal/Erdos176/ThirtyOne.lean) |

El [teorema de minimalidad](formal/Erdos176/Initial.lean) considera el conjunto de primos $p\ge11$ en los que falla la fórmula. El resultado depende de las cotas superiores de los seis primos anteriores y de la construcción en 960. El valor exacto de 31 se demuestra aparte.

## Conjetura de Goss

La [prueba por recuento de pares](notes/four.md) da **$N(k,2)\le k^2+\lfloor k/2\rfloor$** para todo $k\ge2$. [Lean verifica el teorema completo](formal/Erdos176/Four/Bound.lean). Se deduce que el límite superior de $N(k,2)/k^2$ es 1 y que el cociente tiende a 1 a lo largo de los primos. El [argumento anterior por bloques](notes/linear.md) daba una diferencia máxima de $3k$.

La [cota propuesta por Goss](https://zenodo.org/records/21430486) es $N(k,2)\le k^2$ para todo $k\ge2$. La [reducción a una desigualdad explícita](notas/goss.md) cubre el caso par y da dos familias de pesos para los impares. Usamos el [verificador entero](pruebas/goss.cpp) en 101 longitudes, la [comparación corta](notes/square.md#3-short-comparison) en 860 y el [recuento detallado por columnas](notes/profile.md) en las ocho restantes por debajo de 1940. La [guía de reproducción](notes/square.md#5-reproduction) reúne las comprobaciones. El [verificador en Lean](notes/goss.md#running-the-proof-in-lean) puede reconstruir los factores a partir de la longitud.

## Cómo revisarlo

La [refutación autónoma](pruebas/Contraejemplo31.lean) se comprueba copiando solo ese archivo y usando Lean 4.28.0. No necesita mathlib ni archivos de pesos. Su informe de axiomas contiene solo `propext` y `Quot.sound`.

~~~sh
lean pruebas/Contraejemplo31.lean
~~~

Otra opción es enumerar las progresiones del contraejemplo con Python 3.10 o posterior.

~~~sh
python pruebas/mersenne.py
~~~

El [verificador rápido](pruebas/primos.cpp) enumera los primos y las progresiones, comprueba los ejemplos inferiores y reconstruye los certificados de cuadrados enteros. Usa enteros de 64 bits con detección de desbordamiento en los cálculos de la prueba. Desde la raíz, con GCC o Clang, se ejecuta

~~~sh
mkdir -p tmp
g++ -O2 -std=c++17 pruebas/primos.cpp -o tmp/primos176
tmp/primos176
~~~

También se puede hacer toda la comprobación con la biblioteca estándar de Python. El [primer programa](pruebas/independiente.py) reconstruye las dos desigualdades con enteros de precisión arbitraria. El bucle y el último comando comprueban de nuevo las cotas superiores mediante complementos de Schur.

~~~sh
python pruebas/independiente.py
for k in 11 13 17 19 23 29; do
    python pruebas/certificado_paridad.py "resultados/cota${k}paridad.txt"
done
python pruebas/certificado_entero.py resultados/cota31.txt
~~~

Los verificadores leen los mismos pesos y no necesitan el optimizador. La [búsqueda numérica](notas/busqueda.md) y el [descarte parcial por SAT](notas/seis.md) se documentan aparte.

## Cotas generales

- **Umbral raíz exacta.** [Ventanas a varias distancias](notas/multiescala.md) da $N(k,\sqrt{k})=O(k^{5/2}/\log k)$. La versión escrita con todas las distancias da la constante asintótica 8. Lean comprueba una fórmula finita con potencias de dos que implica el mismo orden y constante asintótica $64\log 2$. Para $k$ moderado también se puede usar [la cota sin logaritmo](notas/raiz.md).
- **Umbral dos.** El [peso de cuarto grado](notes/quartic.md) da $N(k,2)\le\lceil9(k^2-1)/5\rceil-1$ para $k\ge3$. La [prueba en Lean](formal/Erdos176/Quartic/Bound.lean) usa solo los axiomas habituales de mathlib. La [comprobación algebraica](pruebas/quartic.py) usa aritmética entera. Lean verifica también las cotas anteriores de [coeficiente 39/20](notas/constante.md) y [coeficiente dos](notas/cotas.md).
- **Umbral proporcional.** La [nota sobre escalas emparejadas](notas/proporcional.md) adapta una construcción anterior para explicar la respuesta negativa y las consecuencias para umbrales variables.

## Qué estaba resuelto

Las tres preguntas sobre cotas exponenciales del [enunciado de Erdős y Graham](https://www.erdosproblems.com/176) ya contaban con respuestas propuestas. Kenta Kitamura formalizó cotas polinómicas en Lean para [dos](https://github.com/KitaKen1/erdos176-nk2-polynomial-bound-lean) y [raíz de k](https://github.com/KitaKen1/erdos176-nksqrtk-polynomial-bound-lean). Para una proporción fija, [la colección de Cinna Davis](https://itsdavis.com/solved-conjectures/results/erdos-176-proportional/) presenta una prueba que excluye toda cota exponencial. Su página declara el resultado formalizado en Lean e indica que la prueba escrita no tiene revisión matemática independiente.

[AItoBit](https://github.com/AItoBit/erdos176-palomar) formalizó cotas cúbicas para discrepancia dos y para una fracción fija de la raíz cuadrada. [*Quadratic Bounds*](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/tree/v1.0.0) demostró $N(k,2)\le18k^2$ en Lean.

La [nota de Gram del 4 de diciembre de 2026](https://github.com/73is37backwards/loose-ends/blob/main/problems/erdos_0176/gram_carry_rank.md) es el antecedente directo del [segundo momento ponderado](notas/cotas.md). Da orden cúbico en la raíz exacta y cuadrático por debajo de una fracción fija de la raíz. El [proyecto de Yotam Manor](https://github.com/yotammanor/erdos-176-n19) documenta la dificultad de cerrar la cota superior para 19 por SAT.

Los valores para 11, 13 y 17 ya figuraban en [Lystad](https://zenodo.org/records/21840279) y [DiscrepancyRecords](https://github.com/Leo-Y-Zhang/DiscrepancyRecords). Aquí se han vuelto a certificar para comprobar la minimalidad. Sigue sin establecerse una fórmula para todos los primos impares grandes para los que $p+1$ no es potencia de dos.

## Verificación formal

La [prueba corta en Lean](formal/Erdos176/Exponential.lean) demuestra $N(k,2)\le3^k$ para $k\ge2$ y $N(k,\sqrt{k})\le3^k$ para $k\ge1$. En ambas preguntas de [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/176.lean), la base entera mínima es 3. Para $k=3$ los ocho signos $++--++--$ descartan la base 2. El [control de axiomas](formal/CheckExponential.lean) solo admite los tres habituales de mathlib.

Se usa Lean 4.28.0 y mathlib fijado en [el manifiesto](formal/lake-manifest.json). Con Lean y Lake disponibles, desde la raíz de una copia limpia se ejecuta

```sh
cd formal
lake exe cache get
export LEAN_NUM_THREADS=1
lake build Erdos176.Exponential
lake lean CheckExponential.lean
lake build
lake build Erdos176.Goss.Universal Erdos176.Goss.Mersenne Erdos176.Goss.Asymptotics
lake lean CheckUniversal.lean
lake build Erdos176.Linear.Bound
lake lean CheckLinear.lean
lake build Erdos176.Sieve.Primes
lake lean CheckDensity.lean
```

Los [enunciados generales](formal/Erdos176.lean) se refieren a signos de un intervalo finito. El resultado para la raíz garantiza $S^2>k$, incluso cuando $k$ es un cuadrado. Para la versión con varias escalas, cualquier entero $L\ge1$ con $3\cdot2^L\le\lfloor\sqrt{k}\rfloor$ permite usar

```math
N(k,\sqrt k)\le(k+2^L)\left\lceil\frac{32k(\lfloor\sqrt k\rfloor+2)}L\right\rceil-1.
```

La compilación imprime los axiomas de los resultados. La prueba analítica y la [corrección del verificador](formal/Erdos176/Cert/Forms.lean) utilizan los tres axiomas habituales de mathlib. La refutación para 31 y la clasificación periódica también se comprueban solo con esos axiomas. Los casos finitos de la cota universal, los valores exactos pequeños y la minimalidad emplean además `native_decide`, que confía en el compilador de Lean. Los dos verificadores en Python ofrecen vías de comprobación adicionales.

Para repetir los controles del argumento escrito con la biblioteca estándar, ejecutar desde la raíz

```sh
python pruebas/comprobar_cotas.py
python pruebas/constante.py
```

## Organización

El [barrido inicial](barrido.md) es histórico. Los ficheros de `formal/` son las pruebas en Lean, `notas/` reúne las demostraciones escritas, `resultados/` los datos que permiten comprobarlas y `computo/` los programas de búsqueda. Las descargas locales, entornos, resultados temporales y herramientas, incluido [COPS](https://github.com/1337isnot1337/cops), quedan fuera de Git.
