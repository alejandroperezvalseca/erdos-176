# Problemas clásicos para investigar

20 de diciembre de 2026

> Nota histórica. El [resumen de resultados](README.es.md), la [prueba para 19](notas/certificado.md) y el [contraejemplo en 31](notas/mersenne.md) actualizan las conclusiones de este primer barrido.

Crucé 1.065 enunciados distintos de [Erdős Problems](https://www.erdosproblems.com/tags) con los [estados recopilados por Terence Tao y colaboradores](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml). De ellos, 508 llevaban la etiqueta literal «open». El filtro automático dio prioridad a preguntas con un caso pequeño explícito o un ejemplo verificable. Revisé manualmente una selección. Hay retrasos entre los anuncios y las etiquetas.

1. **[176, progresiones aritméticas](https://www.erdosproblems.com/176)**. Recomiendo determinar un valor exacto, N(19,2). Hay una predicción, se puede verificar un ejemplo en segundos y cada restricción que se demuestre reduce la búsqueda. La pregunta general sobre cotas tiene un alcance mucho mayor.
2. **[288, fracciones unitarias](https://www.erdosproblems.com/288)**. ¿Hay solo un número finito de pares de intervalos de enteros positivos cuyas sumas de recíprocos sumen un entero? Empezaría por intervalos disjuntos y el segundo de longitud uno. Si la primera suma reducida es u/v, el término que falta tiene que ser 1/v y se necesita u ≡ −1 módulo v. El [foro](https://www.erdosproblems.com/forum/discuss/288) ya recoge esta vía. La dificultad es controlar intervalos arbitrariamente grandes.
3. **[944, grafos críticos](https://www.erdosproblems.com/944)**. Buscar un grafo que necesite cuatro colores, admita tres al quitar cualquier vértice y siga necesitando cuatro al quitar cualesquiera una o dos aristas. El [foro](https://www.erdosproblems.com/forum/discuss/944) recoge construcciones para una arista y búsquedas fallidas para dos. Un ejemplo resolvería ese caso, aunque no hay un tamaño objetivo claro.

Descarté el [993](https://arxiv.org/abs/2610.07943) al encontrar un preprint que presenta una segunda prueba de la unimodalidad para bosques, pese a la etiqueta abierta.

## Qué habría que demostrar para 176

N(k,2) es la primera longitud en que toda sucesión de signos contiene una progresión aritmética de k posiciones con suma de valor absoluto al menos dos. Para k impar, evitarlo equivale a que todas esas sumas valgan ±1. La [tabla A398541](https://oeis.org/A398541) consultada termina en k = 17. En el [foro, mensaje 8414](https://www.erdosproblems.com/forum/thread/176#post-8414) se propone N(p,2) = p(p−1)+2 para primos p ≥ 11. No encontré una determinación de N(19,2) en las fuentes revisadas.

**343 funciona.** Escribimos las posiciones por filas de 19, empezando en 1. En las columnas 2 a 19 alternamos − y + horizontalmente, igual en cada fila. En la columna 1 alternamos verticalmente, empezando con +. Una progresión de paso entre 1 y 18 visita cada columna una vez, por primalidad. Las 18 columnas fijas se cancelan. La única de paso 19 recorre la primera columna y suma 1. No caben pasos mayores. El programa comprueba las 3.097 progresiones. Una coloración estrictamente periódica de periodo 19 fallaría ya en la progresión de paso 19.

**344 sigue pendiente.** Las dos primeras columnas tienen 19 posiciones cada una. Las otras tienen 18. Llamaremos variable a una columna en la que aparecen los dos signos. Las dos primeras deben ser variables por el paso 19.

### Una obstrucción elemental para todo primo p = 2m+1 ≥ 5

En p(p−1)+2 posiciones es imposible que solo varíen las dos primeras columnas. Para verlo, supongamos fijas las demás. Su suma es impar y podemos suponerla positiva invirtiendo todos los signos. Denotemos las posiciones de las dos primeras columnas por Aᵢ = 1+ip y Bᵢ = 2+ip, para 0 ≤ i ≤ 2m.

Cada columna contiene al menos m signos positivos por el paso p. Ninguna progresión de paso menor que p puede contener simultáneamente un A positivo y un B positivo, pues sumaría al menos tres. En particular quedan prohibidas estas parejas de positivos.

- Aᵢ y Bᵢ, y también Bᵢ y Aᵢ₊₁, por el paso 1.
- Aᵢ y Bᵢ₊₁ por el paso m+1. Distan dos pasos. Si i < m se puede empezar en Aᵢ, y si i ≥ m se puede terminar en Bᵢ₊₁.

Así, los índices positivos de A y B son disjuntos y no hay índices consecutivos de distinto tipo. En 2m+1 filas, con al menos m de cada tipo, solo caben dos bloques de m separados por una fila vacía. Si A va primero, A₀ y B₂ₘ₋₁ son extremos de una progresión de paso 2m. Si B va primero, B₁ y Aₘ₊₁ pertenecen a la progresión de paso m+1 que empieza en m+2, como segundo y último términos. Ambas opciones contradicen la restricción.

### Comprobación para 19 con hasta cuatro columnas variables

Si hay a lo sumo cuatro, podemos elegir las dos primeras columnas y otras dos libres, permitiendo que alguna sea constante. Hay 136 elecciones. Las restantes 15 son constantes y su contribución c a cada progresión de paso menor que 19 es impar. Por simetría de signo basta considerar c positiva. Si c ≥ 7, ni cuatro signos negativos bastan, así que quedan 1, 3 y 5.

El programa comprueba las 408 posibilidades. Para el paso 19 limita a diez las apariciones de cada signo en cada columna larga. Para los demás pasos exige que la suma de los cuatro signos más c valga ±1. Compara los grupos de posiciones generados directamente y por congruencias. Usa CaDiCaL con cotas de cardinalidad y Glucose con patrones prohibidos, con codificaciones distintas también para las columnas largas. Ambos descartaron todos los casos. Ambos aceptaron el control positivo de 44 posiciones con p = 7 y todas las columnas libres.

**Conclusión computacional**. Una coloración válida de 344 posiciones tendría que variar en al menos cinco columnas. No se han generado certificados externos de insatisfacibilidad ni se ha establecido la originalidad de este resultado parcial. El siguiente objetivo es acotar cuántas columnas pueden variar usando simultáneamente varios pasos. Sin una restricción de ese tipo, el examen de familias pequeñas deja fuera coloraciones muy distintas de la construcción de 343.

Para reproducir desde la carpeta del proyecto con uv y Python, ejecutar sin optimización de aserciones.

```sh
uv run --with python-sat==1.9.dev27 python verificar176.py
```

Utilicé [COPS](https://github.com/1337isnot1337/cops/tree/a6c75c79caba9cd4b8a874819687b7de96eb808b) localmente para consultar fragmentos y localizar funciones. No medí el ahorro de tokens.
