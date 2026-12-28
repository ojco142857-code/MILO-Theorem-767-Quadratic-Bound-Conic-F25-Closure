# Teorema #767 de MILO (`cota_KA_sq_en_N17_mG25`)

**Autor / Author:** Guillermo Antonio Rojas Avilés — MILO, Honda, Tolima, Colombia  
**Sitio web / Website:** https://cuadradosmagicos3x3.com/  
**Fecha / Date:** 27 de diciembre de 2026  
**Verificación formal / Formal verification:** Lean 4.36.0 (`EXIT_CODE = 0`, `0 sorry`, `0 sorryAx`, sin `native_decide`, solo axiomas estándar y `0` axiomas en `agudeza_y_necesidad_767`)  
**Contraste simbólico / Symbolic cross-check:** SymPy 1.14.0 (`SYMPY_767_ALL_OK`)

---

## Español — Descripción científica

Este repositorio contiene la demostración completa, el artículo científico y la formalización autocontenida en Lean 4.36.0 del **Teorema #767** del Índice Maestro de MILO (`CuadradosMagicos3x3.Nivel3.Seccion8_42.cota_KA_sq_en_N17_mG25`, Sección 8.42 de `FORMAL_N3/AuditoriaSeccion8_42.lean`, líneas 34–40).

En el problema de los cuadrados mágicos $3\times 3$ de nueve cuadrados perfectos estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$), distintos y primitivos con las ocho sumas mágicas iguales, el Nivel 3 ($N_3$) estudia los centros triprimos $L = p^a q^b r^c$. En la rama $c = 2$ con $N_* = 17 \equiv 1 \pmod 8$, $z = 1$ y multiplicidad $m_G = 25$, el **Teorema #767 (`cota_KA_sq_en_N17_mG25`)** demuestra que de
$$25 G = 9 K_A^2 + L_A^2 \qquad \text{y} \qquad 25 G < 153 F_2$$
se deduce incondicionalmente la cota cuadrática estricta
$$K_A^2 < 17 F_2.$$

### Motores estructurales formalizados (`Teorema767CotaKAN17mG25Verificado.lean`)

1. **`cota_KA_sq_en_N17_mG25`**: extracto puro del Teorema #767 ($K_A^2 < 17 F_2$).
2. **`puente_identidad_conica_N17_mG25`**: de $25 G = 9 K_A^2 + L_A^2$, $25 G = 17 F^2 + 8 K_A^2$ y $G = \tilde u^2 + F^2$, deduce $K_A^2 + L_A^2 = 17 F^2$, $25 \tilde u^2 + 8 L_A^2 = 128 F^2$ y $25 \tilde u^2 + 8 F^2 = 8 K_A^2$.
3. **`encajonamiento_completo_N17_mG25`**: bajo $\tilde u \ne 0$ y $L_A \ne 0$, invoca el Teorema #767 para deducir $F^2 < K_A^2 < 17 F^2$ y $L_A^2 < 16 F^2$.
4. **`conica_reducida_1800_y_cota_F43`**: bajo $\tilde u = 96 u_{96}$ ($u_{96} \ne 0$) y $L_A = 4 l_4$, deduce la cónica reducida $1800 u_{96}^2 + l_4^2 = F^2$, $1800 < F^2$ y, para $F \ge 0$, la cota óptima $43 \le F$.
5. **`cierre_F25_mG25_767`**: exclusión incondicional de $m_G = 25$ en $F = 25, N_* = 17$.
6. **`agudeza_y_necesidad_767`** (`0` axiomas): testigo exacto de saturación del borde $(G, K_A, L_A, F_2) = (2601, 85, 0, 425)$ y testigo de optimalidad exacta $1800 \cdot 1^2 + 7^2 = 43^2$.
7. **`teorema_maestro_767`**: síntesis unificada del paquete.

### Delimitación honesta del alcance

Este resultado cierra incondicionalmente el caso $m_G = 25$ para todo $0 \le F \le 42$ (en particular $F = 25$) en $N_* = 17, z = 1$ de la rama $c = 2$, y acota toda eventual solución con $F \ge 43$ a la cónica $1800 u_{96}^2 + l_4^2 = F^2$ dentro de $F^2 < K_A^2 < 17 F^2$. No cierra por sí solo $m_G = 25$ para $F \ge 43$, ni $m_G = 1$, ni el cierre global de $N_3$ ni del problema $9/9$ para centros con $\omega(E) \ge 4$.

---

## English — Scientific Description

This repository contains the complete proof, scientific article, and self-contained Lean 4.36.0 formalization of **Theorem #767** from the MILO Master Index (`CuadradosMagicos3x3.Nivel3.Seccion8_42.cota_KA_sq_en_N17_mG25`, Section 8.42 of `FORMAL_N3/AuditoriaSeccion8_42.lean`, lines 34–40).

In the $3\times 3$ magic square of squares problem ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, distinct and primitive, eight equal magic sums), Level 3 ($N_3$) studies triprime centers $L = p^a q^b r^c$. In the $c = 2$ branch at $N_* = 17, z = 1, m_G = 25$, **Theorem #767** proves that $25 G = 9 K_A^2 + L_A^2$ and $25 G < 153 F_2$ unconditionally imply $K_A^2 < 17 F_2$. Combined with the Section 8.42 conic identities, this yields $F^2 < K_A^2 < 17 F^2$, $L_A^2 < 16 F^2$, the reduced conic $1800 u_{96}^2 + l_4^2 = F^2$ with the sharp lower bound $F \ge 43$ (saturated by $1800 \cdot 1^2 + 7^2 = 43^2$), and the unconditional closure of $F = 25$ for $m_G = 25$.

### Honest Scope Delimitation

This result unconditionally closes $m_G = 25$ for all $0 \le F \le 42$ (in particular $F = 25$) in $N_* = 17, z = 1$. By itself, it does not close $m_G = 25$ for $F \ge 43$, $m_G = 1$, the global closure of $N_3$, or the $9/9$ problem for $\omega(E) \ge 4$.

---

## Contenido del paquete (12 archivos) / Package Contents (12 files)

| Archivo / File | Descripción / Description |
| :--- | :--- |
| `Articulo_Cientifico_Teorema_767.pdf` | Artículo científico compilado (A4, márgenes 2.5 cm, 0 `Overfull \hbox`). |
| `Articulo_Cientifico_Teorema_767.tex` | Fuente LaTeX del artículo científico. |
| `Demostracion_Completa_Teorema_767.pdf` | Demostración completa paso a paso compilada (A4, márgenes 2.5 cm). |
| `Demostracion_Completa_Teorema_767.tex` | Fuente LaTeX de la demostración completa. |
| `Teorema767CotaKAN17mG25.lean` | Extracto puro del Teorema #767 (`cota_KA_sq_en_N17_mG25`). |
| `Teorema767CotaKAN17mG25Verificado.lean` | Objetivo Lake con puente de cónica, cota `43 ≤ F`, cierre `F = 25` y Teorema Maestro. |
| `VERIFICACION_FINAL_LEAN.txt` | Resumen certificado de verificación Lean 4.36.0 y SymPy 1.14.0. |
| `verificacion_lean_registro.txt` | Salida literal de compilación y `#print axioms` en Lean 4.36.0. |
| `lakefile.lean` | Configuración Lake del paquete autocontenido `Teorema767CotaKAN17mG25`. |
| `lake-manifest.json` | Manifiesto Lake coherente con `lakefile.lean`. |
| `lean-toolchain` | Cadena de herramientas `leanprover/lean4:v4.36.0`. |
| `README.md` | Documentación científica bilingüe (este archivo). |

## Reproducción local / Local Reproduction

```powershell
$env:LEAN_NUM_THREADS = "1"
lake build -j 1 Teorema767CotaKAN17mG25 Teorema767CotaKAN17mG25Verificado
```
