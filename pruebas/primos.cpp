// Comprobación autocontenida de todos los primos entre 11 y 31.
// Compilar con g++ -O2 -std=c++17 pruebas/primos.cpp -o /tmp/primos176
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Z = std::int64_t;
using Fila = std::vector<std::pair<int, Z>>;

void exigir(bool condicion, const char* mensaje) {
    if (!condicion) throw std::runtime_error(mensaje);
}

// Cada operación relevante se comprueba antes de utilizar su resultado.
// Si algún entero no cabe en 64 bits, se rechaza la prueba.
Z sumar(Z a, Z b) {
    Z c;
    exigir(!__builtin_add_overflow(a, b, &c), "Desbordamiento en una suma");
    return c;
}
Z restar(Z a, Z b) {
    Z c;
    exigir(!__builtin_sub_overflow(a, b, &c), "Desbordamiento en una resta");
    return c;
}
Z multiplicar(Z a, Z b) {
    Z c;
    exigir(!__builtin_mul_overflow(a, b, &c), "Desbordamiento en un producto");
    return c;
}
Z raiz(Z x) {
    exigir(x > 0, "Diagonal no positiva");
    Z lo = 0, hi = Z(1) << 32;
    while (lo + 1 < hi) {
        Z m = (lo + hi) / 2;
        if (m <= x / m) lo = m;
        else hi = m;
    }
    return lo;
}

struct Prueba {
    int n;
    std::vector<Z> matriz;
    Z total = 0;
    explicit Prueba(int longitud) : n(longitud), matriz(n * n, 0) {}

    // Solo se almacena la mitad superior. Las posiciones de v son crecientes.
    void agregar(Z peso, const Fila& v) {
        total = sumar(total, peso);
        for (auto i = v.begin(); i != v.end(); ++i) {
            Z c = multiplicar(peso, i->second);
            Z* fila = &matriz[n * i->first];
            for (auto j = i; j != v.end(); ++j) {
                Z& a = fila[j->first];
                a = sumar(a, multiplicar(c, j->second));
            }
        }
    }

    // Resta vvᵀ para cada columna elegida. Todas las entradas que queden,
    // incluidas las de la fila del pivote, se suman al error final.
    Z margen() {
        exigir(total < 0, "La suma de los pesos debe ser negativa");
        std::vector<Z> v(n);
        for (int h = 0; h < n; ++h) {
            Z p = v[h] = raiz(matriz[n * h + h]);
            for (int j = h + 1; j < n; ++j) {
                Z x = sumar(matriz[n * h + j], p / 2);
                // División con redondeo hacia menos infinito, también si x < 0.
                v[j] = restar(x / p, x % p < 0);
            }
            for (int i = h; i < n; ++i) {
                Z* fila = &matriz[n * i];
                for (int j = i; j < n; ++j)
                    fila[j] = restar(fila[j], multiplicar(v[i], v[j]));
            }
        }
        Z error = 0;
        for (int i = 0; i < n; ++i)
            for (int j = i; j < n; ++j) {
                Z x = matriz[n * i + j];
                error = sumar(error, multiplicar(i == j ? 1 : 2, x < 0 ? restar(0, x) : x));
            }
        Z m = restar(restar(0, total), error);
        exigir(m > 0, "Margen insuficiente");
        return m;
    }
};

Z leer(std::istream& archivo) {
    Z x;
    exigir(bool(archivo >> x), "Falta un entero o su valor queda fuera de rango");
    return x;
}

// En la parte de los primos ordinarios usamos columnas fijas de signos alternos.
// Para 31 usamos el periodo 32. Se comprueba cada progresión explícitamente.
int signo(int p, int i) {
    if (p == 31) return (i / 16) % 2 == 0 ? 1 : -1;
    if (i % p == 0) return (i / p) % 2 == 0 ? 1 : -1;
    return (i % p) % 2 == 0 ? -1 : 1;
}

int verificar(const std::string& carpeta, int p) {
    const int n = p == 31 ? p * p : p * (p - 1) + 2;
    std::string ruta = carpeta + "/cota" + std::to_string(p)
        + (p == 31 ? ".txt" : "paridad.txt");
    std::ifstream archivo(ruta);
    exigir(archivo.is_open(), "No se pudo leer el certificado");
    exigir(leer(archivo) == p && leer(archivo) == n, "Cabecera incorrecta");
    Prueba prueba(n);
    int inferiores = 0, superiores = 0, adicionales = 0;
    for (int d = 1; (p - 1) * d < n; ++d)
        for (int a = 0; a + (p - 1) * d < n; ++a) {
            Fila v;
            int s = 0;
            for (int j = a; j <= a + (p - 1) * d; j += d) {
                v.emplace_back(j, 1);
                s += signo(p, j);
            }
            if (v.back().first < n - 1) {
                exigir(s == 1 || s == -1, "Falla el ejemplo inferior");
                ++inferiores;
            }
            prueba.agregar(leer(archivo), v);
            ++superiores;
        }
    for (int i = 0; i < n; ++i) prueba.agregar(leer(archivo), {{i, 1}});
    std::string linea;
    std::getline(archivo, linea);
    exigir(linea.find_first_not_of(" \t\r") == std::string::npos, "Final de línea inesperado");
    while (std::getline(archivo, linea)) {
        std::istringstream ss(linea);
        const Z w = leer(ss);
        exigir(w < 0, "El peso adicional debe ser negativo");
        Fila v;
        bool impar = false;
        while (!(ss >> std::ws).eof()) {
            Z i = leer(ss), c = leer(ss);
            exigir(0 <= i && i < n && (v.empty() || v.back().first < i),
                   "Posiciones adicionales inválidas o desordenadas");
            v.emplace_back(static_cast<int>(i), c);
            if (c % 2 != 0) impar = !impar;
        }
        exigir(impar, "La forma adicional debe ser impar");
        prueba.agregar(w, v);
        ++adicionales;
    }
    exigir(archivo.eof() && !archivo.bad(), "Error de lectura");
    Z m = prueba.margen();
    std::cout << "N(" << p << ",2) = " << n << "   AP " << inferiores << " / "
              << superiores << "   adicionales " << adicionales << "   margen " << m << std::endl;
    return n;
}

int main(int argc, char** argv) try {
    exigir(argc <= 2, "Uso: primos176 [carpeta_de_certificados]");
    int primero = 0;
    for (int p = 11; p <= 31; ++p) {
        bool primo = true;
        for (int i = 2; i * i <= p; ++i)
            if (p % i == 0) primo = false;
        if (!primo) continue;
        int n = verificar(argc == 2 ? argv[1] : "resultados", p);
        if (!primero && n != p * (p - 1) + 2) primero = p;
    }
    exigir(primero == 31, "Primera excepción distinta de 31");
    std::cout << "Primer contraejemplo primo desde 11 = " << primero << '\n';
    return 0;
} catch (const std::exception& e) {
    std::cerr << "Prueba rechazada. " << e.what() << '\n';
    return 1;
}
