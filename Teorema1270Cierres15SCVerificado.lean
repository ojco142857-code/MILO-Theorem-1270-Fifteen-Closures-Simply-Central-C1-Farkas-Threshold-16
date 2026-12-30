import Teorema1270Cierres15SC

namespace CuadradosMagicos3x3.Nivel3.Seccion8_90.Verificado1270

open CuadradosMagicos3x3.Nivel3.Seccion8_90

/-!
# Verificación estructural y motores del Teorema #1270 de MILO

Este módulo extiende el extracto puro `Teorema1270Cierres15SC.lean` con cuatro motores
estructurales verificados en Lean 4.36.0 + Mathlib:

1. **Motor 1 (`motor_1_fortalecimiento_umbral_16`):** Generalización del motor de Farkas monomial
   a un umbral paramétrico `B ≥ 1` y fortalecimiento exacto de los 15 certificados desde `25`
   hasta el umbral óptimo `16`.
2. **Motor 2 (`motor_2_optimalidad_exacta_umbral_15`):** Demostración constructiva de que `16`
   es el umbral entero mínimo posible: para `B = 15`, el testigo `(15, 15, 113, 15, 113)`
   satisface simultáneamente las cuatro desigualdades del octavo certificado (`[2,-1,-1,-1,-1,-1]`).
3. **Motor 3 (`motor_3_inventario_y_balance_sc_c1`):** Auditoría exacta de los 15 certificados
   (`52` desigualdades monomiales en total, sexto exponente neto idénticamente nulo) y balance
   aritmético de la familia simplemente central en `c = 1` (`34 + 15 = 49`, `64 - 49 = 15`).
4. **Motor 4 (`motor_4_monotonia_todo_umbral_ge_16`):** Monotonía para todo umbral uniforme
   `B ≥ 16` (recuperando en particular el piso `B = 25 = 5^2` de Nivel 3 y todo `p^2` con `p ≥ 5`).
-/

def certValidB (B : ℕ) (cert : List MonTerm) (m0 m1 m2 m3 m4 m5 : Bool) : Bool :=
  !cert.isEmpty &&
  termsValid cert &&
  decide (sumN0 cert ≤ sumP0 cert) &&
  decide (sumN1 cert ≤ sumP1 cert) &&
  decide (sumN2 cert ≤ sumP2 cert) &&
  decide (sumN3 cert ≤ sumP3 cert) &&
  decide (sumN4 cert ≤ sumP4 cert) &&
  decide (sumN5 cert ≤ sumP5 cert) &&
  (m0 || decide (sumP0 cert == sumN0 cert)) &&
  (m1 || decide (sumP1 cert == sumN1 cert)) &&
  (m2 || decide (sumP2 cert == sumN2 cert)) &&
  (m3 || decide (sumP3 cert == sumN3 cert)) &&
  (m4 || decide (sumP4 cert == sumN4 cert)) &&
  (m5 || decide (sumP5 cert == sumN5 cert)) &&
  decide (prodC cert ≤ B ^ ((sumP0 cert - sumN0 cert) + (sumP1 cert - sumN1 cert) +
                            (sumP2 cert - sumN2 cert) + (sumP3 cert - sumN3 cert) +
                            (sumP4 cert - sumN4 cert) + (sumP5 cert - sumN5 cert)))

private lemma powB_le_of_mask {B : ℕ} {x : ℤ} {m : Bool} {p n : ℕ}
    (hx : m = true → (B : ℤ) ≤ x) (hm : (m || decide (p == n)) = true) :
    (B : ℤ) ^ (p - n) ≤ x ^ (p - n) := by
  cases m
  · simp at hm
    rw [hm, Nat.sub_self]; simp
  · exact pow_le_pow_of_le (Int.natCast_nonneg B) (hx rfl) (p - n)

/-- Motor paramétrico de contradicción monomial de Farkas para un umbral arbitrario `B : ℕ`. -/
theorem contradiccion_farkas_monomial_umbral
    (B : ℕ) (cert : List MonTerm) (m0 m1 m2 m3 m4 m5 : Bool)
    (x0 x1 x2 x3 x4 x5 : ℤ)
    (h0 : 0 < x0) (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5)
    (hm0 : m0 = true → (B : ℤ) ≤ x0) (hm1 : m1 = true → (B : ℤ) ≤ x1)
    (hm2 : m2 = true → (B : ℤ) ≤ x2) (hm3 : m3 = true → (B : ℤ) ≤ x3)
    (hm4 : m4 = true → (B : ℤ) ≤ x4) (hm5 : m5 = true → (B : ℤ) ≤ x5)
    (hvalid : certValidB B cert m0 m1 m2 m3 m4 m5 = true)
    (hholds : ∀ t ∈ cert, holdsTerm x0 x1 x2 x3 x4 x5 t) :
    False := by
  cases cert with
  | nil => simp [certValidB] at hvalid
  | cons t ts =>
    simp only [certValidB, List.isEmpty_cons, Bool.not_false, Bool.true_and,
               Bool.and_eq_true, decide_eq_true_eq] at hvalid
    rcases hvalid with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hle0⟩, hle1⟩, hle2⟩, hle3⟩, hle4⟩, hle5⟩,
                                 hk0⟩, hk1⟩, hk2⟩, hk3⟩, hk4⟩, hk5⟩, hcbound⟩
    have hlt := prod_lt_of_holds_nonempty x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5 t ts hv hholds
    let r0 := sumP0 (t :: ts) - sumN0 (t :: ts)
    let r1 := sumP1 (t :: ts) - sumN1 (t :: ts)
    let r2 := sumP2 (t :: ts) - sumN2 (t :: ts)
    let r3 := sumP3 (t :: ts) - sumN3 (t :: ts)
    let r4 := sumP4 (t :: ts) - sumN4 (t :: ts)
    let r5 := sumP5 (t :: ts) - sumN5 (t :: ts)
    have hsplit :
        monProd x0 x1 x2 x3 x4 x5 (sumP0 (t :: ts)) (sumP1 (t :: ts)) (sumP2 (t :: ts))
          (sumP3 (t :: ts)) (sumP4 (t :: ts)) (sumP5 (t :: ts)) =
        monProd x0 x1 x2 x3 x4 x5 r0 r1 r2 r3 r4 r5 *
        monProd x0 x1 x2 x3 x4 x5 (sumN0 (t :: ts)) (sumN1 (t :: ts)) (sumN2 (t :: ts))
          (sumN3 (t :: ts)) (sumN4 (t :: ts)) (sumN5 (t :: ts)) := by
      rw [← monProd_add]
      have e0 : r0 + sumN0 (t :: ts) = sumP0 (t :: ts) := Nat.sub_add_cancel hle0
      have e1 : r1 + sumN1 (t :: ts) = sumP1 (t :: ts) := Nat.sub_add_cancel hle1
      have e2 : r2 + sumN2 (t :: ts) = sumP2 (t :: ts) := Nat.sub_add_cancel hle2
      have e3 : r3 + sumN3 (t :: ts) = sumP3 (t :: ts) := Nat.sub_add_cancel hle3
      have e4 : r4 + sumN4 (t :: ts) = sumP4 (t :: ts) := Nat.sub_add_cancel hle4
      have e5 : r5 + sumN5 (t :: ts) = sumP5 (t :: ts) := Nat.sub_add_cancel hle5
      rw [e0, e1, e2, e3, e4, e5]
    rw [hsplit] at hlt
    have hNpos : 0 < monProd x0 x1 x2 x3 x4 x5 (sumN0 (t :: ts)) (sumN1 (t :: ts)) (sumN2 (t :: ts))
                       (sumN3 (t :: ts)) (sumN4 (t :: ts)) (sumN5 (t :: ts)) :=
      monProd_pos h0 h1 h2 h3 h4 h5 _ _ _ _ _ _
    have hmon_lt : monProd x0 x1 x2 x3 x4 x5 r0 r1 r2 r3 r4 r5 < (prodC (t :: ts) : ℤ) :=
      lt_of_mul_lt_mul_right hlt (le_of_lt hNpos)
    have hq0 : (B : ℤ) ^ r0 ≤ x0 ^ r0 := powB_le_of_mask hm0 hk0
    have hq1 : (B : ℤ) ^ r1 ≤ x1 ^ r1 := powB_le_of_mask hm1 hk1
    have hq2 : (B : ℤ) ^ r2 ≤ x2 ^ r2 := powB_le_of_mask hm2 hk2
    have hq3 : (B : ℤ) ^ r3 ≤ x3 ^ r3 := powB_le_of_mask hm3 hk3
    have hq4 : (B : ℤ) ^ r4 ≤ x4 ^ r4 := powB_le_of_mask hm4 hk4
    have hq5 : (B : ℤ) ^ r5 ≤ x5 ^ r5 := powB_le_of_mask hm5 hk5
    have hBnn : (0 : ℤ) ≤ (B : ℤ) := Int.natCast_nonneg B
    have hB_le : (B : ℤ) ^ (r0 + r1 + r2 + r3 + r4 + r5) ≤ monProd x0 x1 x2 x3 x4 x5 r0 r1 r2 r3 r4 r5 := by
      unfold monProd
      have hp : (B : ℤ) ^ (r0 + r1 + r2 + r3 + r4 + r5) =
                (B : ℤ) ^ r0 * (B : ℤ) ^ r1 * (B : ℤ) ^ r2 * (B : ℤ) ^ r3 * (B : ℤ) ^ r4 * (B : ℤ) ^ r5 := by
        simp only [pow_add]
      rw [hp]
      have s1 := mul_le_mul hq0 hq1 (pow_nonneg hBnn _) (pow_nonneg (le_of_lt h0) _)
      have s2 := mul_le_mul s1 hq2 (pow_nonneg hBnn _) (mul_nonneg (pow_nonneg (le_of_lt h0) _) (pow_nonneg (le_of_lt h1) _))
      have s3 := mul_le_mul s2 hq3 (pow_nonneg hBnn _)
        (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt h0) _) (pow_nonneg (le_of_lt h1) _)) (pow_nonneg (le_of_lt h2) _))
      have s4 := mul_le_mul s3 hq4 (pow_nonneg hBnn _)
        (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt h0) _) (pow_nonneg (le_of_lt h1) _)) (pow_nonneg (le_of_lt h2) _)) (pow_nonneg (le_of_lt h3) _))
      exact mul_le_mul s4 hq5 (pow_nonneg hBnn _)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt h0) _) (pow_nonneg (le_of_lt h1) _)) (pow_nonneg (le_of_lt h2) _)) (pow_nonneg (le_of_lt h3) _)) (pow_nonneg (le_of_lt h4) _))
    have hc_int : (prodC (t :: ts) : ℤ) ≤ (B : ℤ) ^ (r0 + r1 + r2 + r3 + r4 + r5) := by
      have hcast : ((B ^ (r0 + r1 + r2 + r3 + r4 + r5) : ℕ) : ℤ) = (B : ℤ) ^ (r0 + r1 + r2 + r3 + r4 + r5) := by
        push_cast; rfl
      rw [← hcast]
      exact Int.ofNat_le.mpr hcbound
    linarith

/-- **Motor 1 (Fortalecimiento al umbral óptimo `16`):**
    Los 15 certificados de `certs_SC_15` cierran las 15 configuraciones simplemente centrales
    no solo para `F, P1, G, Q1, W ≥ 25`, sino desde el umbral óptimo `16`. -/
theorem motor_1_fortalecimiento_umbral_16 :
    ∀ cert ∈ certs_SC_15, ∀ F P1 G Q1 W : ℤ,
      16 ≤ F → 16 ≤ P1 → 16 ≤ G → 16 ≤ Q1 → 16 ≤ W →
      (∀ t ∈ cert, holdsTerm F P1 G Q1 W 1 t) → False := by
  have hvalid : certs_SC_15.all (fun c => certValidB 16 c true true true true true false) = true := by
    decide
  intro cert hmem F P1 G Q1 W hF hP1 hG hQ1 hW hholds
  have hv : certValidB 16 cert true true true true true false = true :=
    List.all_eq_true.mp hvalid cert hmem
  exact contradiccion_farkas_monomial_umbral 16 cert true true true true true false F P1 G Q1 W 1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun _ => hF) (fun _ => hP1) (fun _ => hG) (fun _ => hQ1) (fun _ => hW) (fun h => by cases h)
    hv hholds

/-- Octavo certificado de `certs_SC_15` (`cfg [2, -1, -1, -1, -1, -1]`, `tot_e = 5`, `rhs = 16^5 = 1048576`). -/
def certSC8 : List MonTerm :=
  [⟨6, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2⟩,
   ⟨2, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 4⟩,
   ⟨2, 0, 0, 4, 0, 0, 0, 1, 2, 0, 0, 2, 0, 4⟩,
   ⟨3, 0, 0, 0, 0, 4, 0, 1, 0, 2, 2, 0, 0, 4⟩]

/-- **Motor 2 (Optimalidad exacta del umbral `16`):**
    El umbral `16` es inmejorable: `certSC8 ∈ certs_SC_15` y el testigo entero positivo
    `(F, P1, G, Q1, W) = (15, 15, 113, 15, 113)` tiene todas sus componentes `≥ 15` y satisface
    simultáneamente todas las desigualdades de `certSC8`. -/
theorem motor_2_optimalidad_exacta_umbral_15 :
    certSC8 ∈ certs_SC_15 ∧
    (15 : ℤ) ≤ 15 ∧ (15 : ℤ) ≤ 15 ∧ (15 : ℤ) ≤ 113 ∧ (15 : ℤ) ≤ 15 ∧ (15 : ℤ) ≤ 113 ∧
    (∀ t ∈ certSC8, holdsTerm 15 15 113 15 113 1 t) := by
  refine ⟨by simp [certSC8, certs_SC_15], by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro t ht
  simp only [certSC8, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
    (unfold holdsTerm monProd; decide)

/-- **Motor 3 (Inventario exacto y balance de la familia simplemente central en `c = 1`):**
    `certs_SC_15` contiene 15 certificados con 52 desigualdades monomiales en total, exponente neto
    idénticamente nulo en la sexta coordenada (`x5 = 1`), y actualiza el balance de `34/64` a `49/64`
    cerradas (dejando `15/64` abiertas). -/
theorem motor_3_inventario_y_balance_sc_c1 :
    certs_SC_15.length = 15 ∧
    certs_SC_15.foldl (fun acc c => acc + c.length) 0 = 52 ∧
    certs_SC_15.all (fun c => decide (sumP5 c = 0) && decide (sumN5 c = 0)) = true ∧
    34 + certs_SC_15.length = 49 ∧
    64 - (34 + certs_SC_15.length) = 15 := by
  decide

/-- **Motor 4 (Monotonía para todo umbral uniforme `B ≥ 16`, incluyendo `B = 25 = 5^2`):**
    Para cualquier umbral `B ≥ 16` y cualesquiera enteros `F, P1, G, Q1, W ≥ B`, ninguno de los
    15 certificados de `certs_SC_15` puede cumplirse simultáneamente. -/
theorem motor_4_monotonia_todo_umbral_ge_16 :
    ∀ B : ℤ, 16 ≤ B →
    ∀ cert ∈ certs_SC_15, ∀ F P1 G Q1 W : ℤ,
      B ≤ F → B ≤ P1 → B ≤ G → B ≤ Q1 → B ≤ W →
      (∀ t ∈ cert, holdsTerm F P1 G Q1 W 1 t) → False := by
  intro B hB cert hmem F P1 G Q1 W hF hP1 hG hQ1 hW hholds
  exact motor_1_fortalecimiento_umbral_16 cert hmem F P1 G Q1 W
    (le_trans hB hF) (le_trans hB hP1) (le_trans hB hG) (le_trans hB hQ1) (le_trans hB hW) hholds

/-- **Teorema Maestro del Paquete #151 (Teorema #1270 de MILO):**
    Reúne el Teorema `#1270` (`cierres_15_simplemente_central_c1`) junto con los cuatro motores
    estructurales de fortalecimiento óptimo (`B = 16`), testigo de frontera (`B = 15`),
    inventario/balance (`52` desigualdades, `34/64 → 49/64`, `15/64` abiertas) y monotonía. -/
theorem teorema_maestro_1270 :
    (certs_SC_15.length = 15 ∧
      ∀ cert ∈ certs_SC_15, ∀ F P1 G Q1 W : ℤ,
        25 ≤ F → 25 ≤ P1 → 25 ≤ G → 25 ≤ Q1 → 25 ≤ W →
        (∀ t ∈ cert, holdsTerm F P1 G Q1 W 1 t) → False) ∧
    (∀ cert ∈ certs_SC_15, ∀ F P1 G Q1 W : ℤ,
      16 ≤ F → 16 ≤ P1 → 16 ≤ G → 16 ≤ Q1 → 16 ≤ W →
      (∀ t ∈ cert, holdsTerm F P1 G Q1 W 1 t) → False) ∧
    (certSC8 ∈ certs_SC_15 ∧
      (15 : ℤ) ≤ 15 ∧ (15 : ℤ) ≤ 15 ∧ (15 : ℤ) ≤ 113 ∧ (15 : ℤ) ≤ 15 ∧ (15 : ℤ) ≤ 113 ∧
      (∀ t ∈ certSC8, holdsTerm 15 15 113 15 113 1 t)) ∧
    (certs_SC_15.length = 15 ∧
      certs_SC_15.foldl (fun acc c => acc + c.length) 0 = 52 ∧
      certs_SC_15.all (fun c => decide (sumP5 c = 0) && decide (sumN5 c = 0)) = true ∧
      34 + certs_SC_15.length = 49 ∧
      64 - (34 + certs_SC_15.length) = 15) ∧
    (∀ B : ℤ, 16 ≤ B →
      ∀ cert ∈ certs_SC_15, ∀ F P1 G Q1 W : ℤ,
        B ≤ F → B ≤ P1 → B ≤ G → B ≤ Q1 → B ≤ W →
        (∀ t ∈ cert, holdsTerm F P1 G Q1 W 1 t) → False) := by
  exact ⟨cierres_15_simplemente_central_c1,
         motor_1_fortalecimiento_umbral_16,
         motor_2_optimalidad_exacta_umbral_15,
         motor_3_inventario_y_balance_sc_c1,
         motor_4_monotonia_todo_umbral_ge_16⟩

#print axioms motor_1_fortalecimiento_umbral_16
#print axioms motor_2_optimalidad_exacta_umbral_15
#print axioms motor_3_inventario_y_balance_sc_c1
#print axioms motor_4_monotonia_todo_umbral_ge_16
#print axioms teorema_maestro_1270

end CuadradosMagicos3x3.Nivel3.Seccion8_90.Verificado1270
