# Teorema #1270 de MILO — 15 nuevos cierres incondicionales en `c = 1` simplemente central (`34/64` a `49/64`)

## Español

### Descripción científica

Este repositorio autocontenido certifica en **Lean 4.36.0 + Mathlib** y **SymPy** el **Teorema #1270** del Índice Maestro del proyecto **MILO** (`cierres_15_simplemente_central_c1`, Sección 8.90, extraído de `FORMAL_N3/CotaCuarticaC1_CierreTotalDC_46Cierres_8_90.lean`, líneas 808–824).

En el ataque a los cuadrados mágicos $3 \times 3$ de nueve cuadrados perfectos estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$), distintos y primitivos con las ocho sumas mágicas iguales, dentro del **Nivel 3** ($\omega(E) = 3$, $E = L^2 = (p^a q^b r^c)^2 = P Q W$ con primos $p, q, r \equiv 1 \pmod 4$), la rama `c = 1` simplemente central consta de `64` configuraciones de signos. El Teorema `#1270` cierra incondicionalmente **15 nuevas configuraciones** (7 en Posición I y 8 en Posición II), elevando el cierre de `34/64` a **`49/64`** y dejando `15/64` abiertas, mediante certificados enteros exactos de **Farkas monomial** sobre las cinco variables activas $F, P_1, G, Q_1, W \ge 25$ (y sexta coordenada fija $x_5 = 1$).

### Enunciado formal y extensión estructural

- **Teorema `#1270` (`cierres_15_simplemente_central_c1`):** la lista `certs_SC_15` contiene exactamente `15` certificados y, para todo certificado $\mathrm{cert} \in \mathrm{certs\_SC\_15}$ y cualesquiera enteros $F, P_1, G, Q_1, W \ge 25$, es imposible que se cumplan simultáneamente todas las desigualdades monomiales `holdsTerm F P1 G Q1 W 1 t` para $t \in \mathrm{cert}$.
- **Motor 1 (`motor_1_fortalecimiento_umbral_16`):** fortalecimiento paramétrico desde el umbral natural $B = 25 = 5^2$ hasta el umbral entero óptimo **$B = 16$**.
- **Motor 2 (`motor_2_optimalidad_exacta_umbral_15`):** prueba constructiva de que $B = 16$ es inmejorable: para $B = 15$, el testigo entero $(F, P_1, G, Q_1, W) = (15, 15, 113, 15, 113)$ satisface estrictamente las cuatro desigualdades del octavo certificado (`[2, -1, -1, -1, -1, -1]`, donde $\mathrm{tot\_e} = 5$ y $\mathrm{prodC} = 2^{20} = 16^5 = 1\,048\,576$).
- **Motor 3 (`motor_3_inventario_y_balance_sc_c1`):** auditoría exacta de `15` certificados, `52` desigualdades monomiales, sexto exponente neto idénticamente nulo y balance `34 + 15 = 49`, `64 - 49 = 15`.
- **Motor 4 (`motor_4_monotonia_todo_umbral_ge_16`):** extensión monótona a todo umbral uniforme $B \ge 16$ (recuperando $B = 25$ y todo $p^2$ con $p \ge 5$).

### Delimitación honesta del alcance

Este resultado cierra incondicionalmente **15 configuraciones** de la familia simplemente central en `c = 1` (llevándola de `34/64` a `49/64` cerradas). No cierra por sí solo las `15/64` configuraciones simplemente centrales restantes, ni las `64/128` triplemente no centrales abiertas en `c = 1`, ni el Nivel 3 global ($N_3$), ni el problema general $9/9$ con $\omega(E) \ge 4$.

### Contenido del paquete (12 archivos canónicos)

1. `Articulo_Cientifico_Teorema_1270.pdf` / `Articulo_Cientifico_Teorema_1270.tex`
2. `Demostracion_Completa_Teorema_1270.pdf` / `Demostracion_Completa_Teorema_1270.tex`
3. `Teorema1270Cierres15SC.lean` (extracto puro autocontenido del Teorema `#1270`)
4. `Teorema1270Cierres15SCVerificado.lean` (Motores 1–4 y `teorema_maestro_1270`)
5. `README.md`
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` (`leanprover/lean4:v4.36.0`)

---

## English

### Scientific Description

This self-contained repository formally certifies in **Lean 4.36.0 + Mathlib** and **SymPy** **Theorem #1270** of the **MILO** Master Index (`cierres_15_simplemente_central_c1`, Section 8.90, extracted from `FORMAL_N3/CotaCuarticaC1_CierreTotalDC_46Cierres_8_90.lean`, lines 808–824).

Within the study of strictly positive $3 \times 3$ magic squares of nine distinct primitive integer squares ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, eight equal magic sums) at **Level 3** ($\omega(E) = 3$, $E = L^2 = (p^a q^b r^c)^2 = P Q W$ with primes $p, q, r \equiv 1 \pmod 4$), the simply-central `c = 1` branch consists of `64` sign configurations. Theorem `#1270` unconditionally closes **15 new configurations** (7 in Position I and 8 in Position II), advancing the closure from `34/64` to **`49/64`** (leaving `15/64` open) via exact integer **monomial Farkas certificates** over the five active variables $F, P_1, G, Q_1, W \ge 25$ (with fixed sixth coordinate $x_5 = 1$).

### Structural Extensions and Sharpness

- **Engine 1 (`motor_1_fortalecimiento_umbral_16`):** strengthens the uniform lower bound from $B = 25 = 5^2$ down to the optimal integer threshold **$B = 16$**.
- **Engine 2 (`motor_2_optimalidad_exacta_umbral_15`):** proves exact sharpness at $B = 16$: at $B = 15$, the integer witness $(F, P_1, G, Q_1, W) = (15, 15, 113, 15, 113)$ strictly satisfies all four monomial inequalities of the eighth certificate (`[2, -1, -1, -1, -1, -1]`, where $\mathrm{tot\_e} = 5$ and $\mathrm{prodC} = 2^{20} = 16^5 = 1\,048\,576$).
- **Engine 3 (`motor_3_inventario_y_balance_sc_c1`):** verifies the exact inventory (`15` certificates, `52` monomial inequalities, identically zero sixth net exponent) and balance (`34 + 15 = 49`, `64 - 49 = 15`).
- **Engine 4 (`motor_4_monotonia_todo_umbral_ge_16`):** monotonicity for every uniform threshold $B \ge 16$.

### Honest Scope Delimitation

This theorem unconditionally closes **15 configurations** in the simply-central `c = 1` family (`34/64` to `49/64`). It does not by itself close the remaining `15/64` simply-central configurations, the `64/128` open triply non-central configurations in `c = 1`, global Level 3 ($N_3$), or the general $9/9$ problem for $\omega(E) \ge 4$.

### Author

- **Guillermo Antonio Rojas Avilés** — MILO, Honda, Tolima, Colombia (`https://cuadradosmagicos3x3.com/`)
