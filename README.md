# Erdős 176

Investigación sobre la [discrepancia de progresiones aritméticas de longitud fija](https://www.erdosproblems.com/176). El objetivo es determinar cotas para N(k,ℓ), la menor longitud que obliga a una progresión de k términos cuya suma de signos tenga valor absoluto al menos ℓ.

- [Selección inicial y primer descarte para 19](barrido.md). Es una nota histórica de partida.
- [Comprobador de la construcción de longitud 343 y del descarte con hasta cuatro columnas variables](verificar176.py).

Para repetir la comprobación inicial, ejecutar desde la raíz con Python sin optimización de aserciones.

```sh
uv run --with python-sat==1.9.dev27 python verificar176.py
```

Las descargas y los resultados voluminosos generados localmente se excluyen del control de versiones. El trabajo es exploratorio y cada resultado indica su alcance.
