# Erdős 176 · Discrepancia de progresiones de longitud fija

Sea $N(k,\ell)$ la menor longitud que obliga a **toda** sucesión de signos a contener una progresión aritmética de $k$ posiciones y paso entero positivo cuya suma tiene valor absoluto al menos $\ell$.

## La fórmula para primos falla en 31

La [construcción de periodo 32](notas/mersenne.md) evita el umbral en 960 posiciones. Así $N(31,2)\ge961$, por encima del valor conjeturado 932. En general, si $k=2^m-1$ con $m\ge2$, se obtiene $N(k,2)\ge k^2$ por emparejamiento de términos.

La [clasificación de periodos cortos](notas/periodos.md) demuestra que, para $k\ge7$ impar y $N=k(k-1)+2$, un contraejemplo de periodo $T\le2k$ existe si y solo si $k+1$ es potencia de dos. En ese caso $T=k+1$ y la segunda mitad del patrón es la primera con signo invertido. Para los demás $k$ impares, la clasificación deja abiertas las sucesiones de periodo mayor.

## Valores exactos

**$N(19,2)=344$.** Existe un ejemplo en 343 y en 344 una combinación de cuadrados enteros descarta cualquier ejemplo. La [prueba con el certificado](notas/certificado.md) explica ambos lados y los antecedentes. El [teorema de Lean](formal/Erdos176/Nineteen.lean) establece la equivalencia para todo tamaño del intervalo.

**$N(23,2)=508$.** El mismo método da el siguiente caso primo. Hay un ejemplo en 507 y un [certificado independiente para 508](notas/veintitres.md). La [formalización para 23](formal/Erdos176/TwentyThree.lean) reutiliza el verificador general.

**$N(31,2)=961$.** La [cota superior en 961](notas/treintayuno.md) solo necesita cuadrados de coordenadas y progresiones. El [teorema exacto](formal/Erdos176/ThirtyOne.lean) combina ambas desigualdades. La [refutación para los primos](formal/Erdos176/Mersenne.lean) es una demostración simbólica en Lean que no usa el certificado.

Para verificar las tres igualdades desde la raíz del proyecto basta Python 3, sin dependencias.

```sh
python pruebas/independiente.py
```

Ese programa comprueba las 3097, 5589 y 14 880 progresiones de los ejemplos inferiores y descompone cada matriz en cuadrados con un error entero acotado. Un segundo programa comprueba las cotas superiores mediante complementos de Schur.

```sh
python pruebas/certificado_paridad.py resultados/cota19paridad.txt
python pruebas/certificado_paridad.py resultados/cota23paridad.txt
python pruebas/certificado_entero.py resultados/cota31.txt
```

Los dos verificadores leen los mismos archivos de pesos para [19](resultados/cota19paridad.txt), [23](resultados/cota23paridad.txt) y [31](resultados/cota31.txt). La [búsqueda numérica](notas/busqueda.md) y el [descarte parcial por SAT](notas/seis.md) se documentan aparte. Verificar los valores exactos no requiere un optimizador ni un solver SAT.

## Cotas generales

- **Umbral raíz exacta.** [Ventanas a varias distancias](notas/multiescala.md) da $N(k,\sqrt{k})=O(k^{5/2}/\log k)$. La versión escrita con todas las distancias da la constante asintótica 8. Lean comprueba una fórmula finita con potencias de dos que implica el mismo orden y constante asintótica $64\log 2$. Para $k$ moderado también se puede usar [la cota sin logaritmo](notas/raiz.md).
- **Umbral dos.** La [segunda aplicación del método de cuadrados](notas/constante.md) da $N(k,2)\le\lceil39(k-1)^2/20\rceil+6(k-1)+1$ para $k\ge2$. Lean comprueba esta fórmula y [la cota complementaria](notas/cotas.md) $2k^2-3$ para $k\ge3$. Conviene tomar el mínimo cuando ambas son aplicables.
- **Umbral proporcional.** La [nota sobre escalas emparejadas](notas/proporcional.md) adapta una construcción anterior para explicar la respuesta negativa y las consecuencias para umbrales variables.

## Qué estaba resuelto

Las tres preguntas sobre cotas exponenciales del [enunciado de Erdős y Graham](https://www.erdosproblems.com/176) ya contaban con respuestas propuestas. Kenta Kitamura formalizó cotas polinómicas en Lean para [dos](https://github.com/KitaKen1/erdos176-nk2-polynomial-bound-lean) y [raíz de k](https://github.com/KitaKen1/erdos176-nksqrtk-polynomial-bound-lean). Para una proporción fija, [la colección de Cinna Davis](https://itsdavis.com/solved-conjectures/results/erdos-176-proportional/) presenta un argumento escrito que excluye toda cota exponencial.

La [nota de Gram del 4 de diciembre de 2026](https://github.com/73is37backwards/loose-ends/blob/main/problems/erdos_0176/gram_carry_rank.md) es el antecedente directo del [segundo momento ponderado](notas/cotas.md). Da orden cúbico en la raíz exacta y cuadrático por debajo de una fracción fija de la raíz. El [proyecto de Yotam Manor](https://github.com/yotammanor/erdos-176-n19) documenta la dificultad de cerrar la cota superior para 19 por SAT.

La prioridad de las mejoras y de los cálculos exactos requiere contraste externo. Sigue sin establecerse una fórmula para todos los primos impares grandes ni la constante óptima de las cotas generales.

## Verificación formal

Se usa Lean 4.28.0 y mathlib fijado en [el manifiesto](formal/lake-manifest.json). Con Lean y Lake disponibles, desde la raíz de una copia limpia se ejecuta

```sh
cd formal
lake exe cache get
lake build
```

Los [enunciados generales](formal/Erdos176.lean) se refieren a signos de un intervalo finito. El resultado para la raíz garantiza $S^2>k$, incluso cuando $k$ es un cuadrado. Para la versión con varias escalas, cualquier entero $L\ge1$ con $3\cdot2^L\le\lfloor\sqrt{k}\rfloor$ permite usar

$$
N(k,\sqrt k)\le(k+2^L)\left\lceil\frac{32k(\lfloor\sqrt k\rfloor+2)}L\right\rceil-1.
$$

La compilación imprime los axiomas de los resultados. Las cotas generales y la [corrección del verificador](formal/Erdos176/Cert/Forms.lean) utilizan los tres axiomas habituales de mathlib. Los cálculos concretos de los certificados para 19, 23 y 31 emplean además `native_decide`, que confía en el compilador de Lean. Los dos verificadores en Python ofrecen vías de comprobación adicionales.

Para repetir los controles del argumento escrito con la biblioteca estándar, ejecutar desde la raíz

```sh
python pruebas/comprobar_cotas.py
python pruebas/constante.py
```

## Organización

El [barrido inicial](barrido.md) es histórico. Los ficheros de `formal/` son las pruebas en Lean, `notas/` reúne las demostraciones escritas, `resultados/` los datos que permiten comprobarlas y `computo/` los programas de búsqueda. Las descargas locales, entornos, resultados temporales y herramientas, incluido [COPS](https://github.com/1337isnot1337/cops), quedan fuera de Git.
