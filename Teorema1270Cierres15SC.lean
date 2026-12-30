import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace CuadradosMagicos3x3.Nivel3.Seccion8_90

/-!
# Teorema #1270 de MILO (`cierres_15_simplemente_central_c1`)

Extracto autocontenido del Teorema `#1270` del Índice Maestro de MILO, procedente de
`FORMAL_N3/CotaCuarticaC1_CierreTotalDC_46Cierres_8_90.lean` (Sección 8.90, L417–L738 y L808–L824).

Cierra incondicionalmente 15 nuevas configuraciones de la familia simplemente central en `c = 1`
(elevando el balance de `34/64` a `49/64` cerradas y dejando `15/64` abiertas) mediante
certificados enteros exactos de Farkas monomial sobre variables `F, P1, G, Q1, W ≥ 25`.
-/

structure MonTerm where
  w  : ℕ
  p0 : ℕ
  p1 : ℕ
  p2 : ℕ
  p3 : ℕ
  p4 : ℕ
  p5 : ℕ
  n0 : ℕ
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  n4 : ℕ
  n5 : ℕ
  C  : ℕ

def monProd (x0 x1 x2 x3 x4 x5 : ℤ) (a0 a1 a2 a3 a4 a5 : ℕ) : ℤ :=
  x0 ^ a0 * x1 ^ a1 * x2 ^ a2 * x3 ^ a3 * x4 ^ a4 * x5 ^ a5

def holdsTerm (x0 x1 x2 x3 x4 x5 : ℤ) (t : MonTerm) : Prop :=
  monProd x0 x1 x2 x3 x4 x5 t.p0 t.p1 t.p2 t.p3 t.p4 t.p5 <
    (t.C : ℤ) * monProd x0 x1 x2 x3 x4 x5 t.n0 t.n1 t.n2 t.n3 t.n4 t.n5

def sumP0 : List MonTerm → ℕ | [] => 0 | t :: ts => t.w * t.p0 + sumP0 ts
def sumP1 : List MonTerm → ℕ | [] => 0 | t :: ts => t.w * t.p1 + sumP1 ts
def sumP2 : List MonTerm → ℕ | [] => 0 | t :: ts => t.w * t.p2 + sumP2 ts
def sumP3 : List MonTerm → ℕ | [] => 0 | t :: ts => t.w * t.p3 + sumP3 ts
def sumP4 : List MonTerm → ℕ | [] => 0 | t :: ts => t.w * t.p4 + sumP4 ts
def sumP5 : List MonTerm → ℕ | [] => 0 | t :: ts => t.w * t.p5 + sumP5 ts

def sumN0 : List MonTerm → ℕ | [] => 0 | t :: ts => t.w * t.n0 + sumN0 ts
def sumN1 : List MonTerm → ℕ | [] => 0 | t :: ts => t.w * t.n1 + sumN1 ts
def sumN2 : List MonTerm → ℕ | [] => 0 | t :: ts => t.w * t.n2 + sumN2 ts
def sumN3 : List MonTerm → ℕ | [] => 0 | t :: ts => t.w * t.n3 + sumN3 ts
def sumN4 : List MonTerm → ℕ | [] => 0 | t :: ts => t.w * t.n4 + sumN4 ts
def sumN5 : List MonTerm → ℕ | [] => 0 | t :: ts => t.w * t.n5 + sumN5 ts

def prodC : List MonTerm → ℕ | [] => 1 | t :: ts => t.C ^ t.w * prodC ts

def termsValid : List MonTerm → Bool
  | [] => true
  | t :: ts => decide (1 ≤ t.w) && decide (1 ≤ t.C) && termsValid ts

def certValid (cert : List MonTerm) (m0 m1 m2 m3 m4 m5 : Bool) : Bool :=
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
  decide (prodC cert ≤ 25 ^ ((sumP0 cert - sumN0 cert) + (sumP1 cert - sumN1 cert) +
                             (sumP2 cert - sumN2 cert) + (sumP3 cert - sumN3 cert) +
                             (sumP4 cert - sumN4 cert) + (sumP5 cert - sumN5 cert)))

lemma monProd_pos {x0 x1 x2 x3 x4 x5 : ℤ}
    (h0 : 0 < x0) (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5)
    (a0 a1 a2 a3 a4 a5 : ℕ) :
    0 < monProd x0 x1 x2 x3 x4 x5 a0 a1 a2 a3 a4 a5 := by
  unfold monProd
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (pow_pos h0 _) (pow_pos h1 _))
    (pow_pos h2 _)) (pow_pos h3 _)) (pow_pos h4 _)) (pow_pos h5 _)

lemma monProd_add (x0 x1 x2 x3 x4 x5 : ℤ)
    (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ) :
    monProd x0 x1 x2 x3 x4 x5 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) =
    monProd x0 x1 x2 x3 x4 x5 a0 a1 a2 a3 a4 a5 * monProd x0 x1 x2 x3 x4 x5 b0 b1 b2 b3 b4 b5 := by
  simp only [monProd, pow_add]; ring

lemma monProd_pow (x0 x1 x2 x3 x4 x5 : ℤ)
    (a0 a1 a2 a3 a4 a5 w : ℕ) :
    (monProd x0 x1 x2 x3 x4 x5 a0 a1 a2 a3 a4 a5) ^ w =
    monProd x0 x1 x2 x3 x4 x5 (w * a0) (w * a1) (w * a2) (w * a3) (w * a4) (w * a5) := by
  simp only [monProd, mul_pow, ← pow_mul, Nat.mul_comm]

lemma pow_lt_pow_of_pos {a b : ℤ} (ha : 0 < a) (hab : a < b) :
    ∀ w : ℕ, 1 ≤ w → a ^ w < b ^ w := by
  intro w hw
  cases w with
  | zero => omega
  | succ k =>
    induction k with
    | zero => simpa using hab
    | succ m ih =>
      have hm := ih (by omega)
      rw [pow_succ a (m + 1), pow_succ b (m + 1)]
      exact mul_lt_mul'' hm hab (le_of_lt (pow_pos ha (m + 1))) (le_of_lt ha)

lemma pow_le_pow_of_le {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : ℕ, a ^ n ≤ b ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hab ha (pow_nonneg (le_trans ha hab) _)

lemma prod_le_of_holds (x0 x1 x2 x3 x4 x5 : ℤ)
    (h0 : 0 < x0) (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5) :
    ∀ ts : List MonTerm, termsValid ts = true → (∀ t ∈ ts, holdsTerm x0 x1 x2 x3 x4 x5 t) →
      monProd x0 x1 x2 x3 x4 x5 (sumP0 ts) (sumP1 ts) (sumP2 ts) (sumP3 ts) (sumP4 ts) (sumP5 ts) ≤
      (prodC ts : ℤ) *
      monProd x0 x1 x2 x3 x4 x5 (sumN0 ts) (sumN1 ts) (sumN2 ts) (sumN3 ts) (sumN4 ts) (sumN5 ts) := by
  intro ts
  induction ts with
  | nil =>
    intro _ _
    simp [sumP0, sumP1, sumP2, sumP3, sumP4, sumP5, sumN0, sumN1, sumN2, sumN3, sumN4, sumN5, prodC, monProd]
  | cons t ts ih =>
    intro hv hholds
    simp only [termsValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨hw, hC⟩, hts⟩
    have ht : holdsTerm x0 x1 x2 x3 x4 x5 t := hholds t (by simp)
    have hrest := ih hts (fun u hu => hholds u (by simp [hu]))
    have hLpos : 0 < monProd x0 x1 x2 x3 x4 x5 t.p0 t.p1 t.p2 t.p3 t.p4 t.p5 :=
      monProd_pos h0 h1 h2 h3 h4 h5 _ _ _ _ _ _
    have hpow : (monProd x0 x1 x2 x3 x4 x5 t.p0 t.p1 t.p2 t.p3 t.p4 t.p5) ^ t.w <
                ((t.C : ℤ) * monProd x0 x1 x2 x3 x4 x5 t.n0 t.n1 t.n2 t.n3 t.n4 t.n5) ^ t.w :=
      pow_lt_pow_of_pos hLpos ht t.w hw
    rw [monProd_pow, mul_pow, monProd_pow] at hpow
    have hLrest : 0 < monProd x0 x1 x2 x3 x4 x5 (sumP0 ts) (sumP1 ts) (sumP2 ts) (sumP3 ts) (sumP4 ts) (sumP5 ts) :=
      monProd_pos h0 h1 h2 h3 h4 h5 _ _ _ _ _ _
    have hRhead : 0 ≤ (t.C : ℤ) ^ t.w * monProd x0 x1 x2 x3 x4 x5 (t.w * t.n0) (t.w * t.n1) (t.w * t.n2) (t.w * t.n3) (t.w * t.n4) (t.w * t.n5) :=
      le_of_lt (lt_trans (monProd_pos h0 h1 h2 h3 h4 h5 _ _ _ _ _ _) hpow)
    have hmul := mul_le_mul (le_of_lt hpow) hrest (le_of_lt hLrest) hRhead
    simp only [sumP0, sumP1, sumP2, sumP3, sumP4, sumP5, sumN0, sumN1, sumN2, sumN3, sumN4, sumN5, prodC]
    rw [monProd_add, monProd_add]
    have hcast : ((t.C ^ t.w * prodC ts : ℕ) : ℤ) = (t.C : ℤ) ^ t.w * (prodC ts : ℤ) := by
      push_cast; rfl
    rw [hcast]
    linarith

lemma prod_lt_of_holds_nonempty (x0 x1 x2 x3 x4 x5 : ℤ)
    (h0 : 0 < x0) (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5)
    (t : MonTerm) (ts : List MonTerm)
    (hv : termsValid (t :: ts) = true)
    (hholds : ∀ u ∈ t :: ts, holdsTerm x0 x1 x2 x3 x4 x5 u) :
    monProd x0 x1 x2 x3 x4 x5 (sumP0 (t :: ts)) (sumP1 (t :: ts)) (sumP2 (t :: ts))
      (sumP3 (t :: ts)) (sumP4 (t :: ts)) (sumP5 (t :: ts)) <
    (prodC (t :: ts) : ℤ) *
    monProd x0 x1 x2 x3 x4 x5 (sumN0 (t :: ts)) (sumN1 (t :: ts)) (sumN2 (t :: ts))
      (sumN3 (t :: ts)) (sumN4 (t :: ts)) (sumN5 (t :: ts)) := by
  simp only [termsValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨hw, hC⟩, hts⟩
  have ht : holdsTerm x0 x1 x2 x3 x4 x5 t := hholds t (by simp)
  have hrest := prod_le_of_holds x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5 ts hts (fun u hu => hholds u (by simp [hu]))
  have hLpos : 0 < monProd x0 x1 x2 x3 x4 x5 t.p0 t.p1 t.p2 t.p3 t.p4 t.p5 :=
    monProd_pos h0 h1 h2 h3 h4 h5 _ _ _ _ _ _
  have hpow : (monProd x0 x1 x2 x3 x4 x5 t.p0 t.p1 t.p2 t.p3 t.p4 t.p5) ^ t.w <
              ((t.C : ℤ) * monProd x0 x1 x2 x3 x4 x5 t.n0 t.n1 t.n2 t.n3 t.n4 t.n5) ^ t.w :=
    pow_lt_pow_of_pos hLpos ht t.w hw
  rw [monProd_pow, mul_pow, monProd_pow] at hpow
  have hLrest : 0 < monProd x0 x1 x2 x3 x4 x5 (sumP0 ts) (sumP1 ts) (sumP2 ts) (sumP3 ts) (sumP4 ts) (sumP5 ts) :=
    monProd_pos h0 h1 h2 h3 h4 h5 _ _ _ _ _ _
  have hRhead : 0 < (t.C : ℤ) ^ t.w * monProd x0 x1 x2 x3 x4 x5 (t.w * t.n0) (t.w * t.n1) (t.w * t.n2) (t.w * t.n3) (t.w * t.n4) (t.w * t.n5) :=
    lt_trans (monProd_pos h0 h1 h2 h3 h4 h5 _ _ _ _ _ _) hpow
  have hstep1 := mul_lt_mul_of_pos_right hpow hLrest
  have hstep2 := mul_le_mul_of_nonneg_left hrest (le_of_lt hRhead)
  have hlt := lt_of_lt_of_le hstep1 hstep2
  simp only [sumP0, sumP1, sumP2, sumP3, sumP4, sumP5, sumN0, sumN1, sumN2, sumN3, sumN4, sumN5, prodC]
  rw [monProd_add, monProd_add]
  have hcast : ((t.C ^ t.w * prodC ts : ℕ) : ℤ) = (t.C : ℤ) ^ t.w * (prodC ts : ℤ) := by
    push_cast; rfl
  rw [hcast]
  linarith

private lemma pow25_le_of_mask {x : ℤ} {m : Bool} {p n : ℕ}
    (hx : m = true → 25 ≤ x) (hm : (m || decide (p == n)) = true) :
    (25 : ℤ) ^ (p - n) ≤ x ^ (p - n) := by
  cases m
  · simp at hm
    rw [hm, Nat.sub_self]; simp
  · exact pow_le_pow_of_le (by omega) (hx rfl) (p - n)

/-- Motor universal de contradicción monomial de Farkas sobre variables activas `≥ 25`. -/
theorem contradiccion_farkas_monomial
    (cert : List MonTerm) (m0 m1 m2 m3 m4 m5 : Bool)
    (x0 x1 x2 x3 x4 x5 : ℤ)
    (h0 : 0 < x0) (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5)
    (hm0 : m0 = true → 25 ≤ x0) (hm1 : m1 = true → 25 ≤ x1) (hm2 : m2 = true → 25 ≤ x2)
    (hm3 : m3 = true → 25 ≤ x3) (hm4 : m4 = true → 25 ≤ x4) (hm5 : m5 = true → 25 ≤ x5)
    (hvalid : certValid cert m0 m1 m2 m3 m4 m5 = true)
    (hholds : ∀ t ∈ cert, holdsTerm x0 x1 x2 x3 x4 x5 t) :
    False := by
  cases cert with
  | nil => simp [certValid] at hvalid
  | cons t ts =>
    simp only [certValid, List.isEmpty_cons, Bool.not_false, Bool.true_and,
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
    have hq0 : (25 : ℤ) ^ r0 ≤ x0 ^ r0 := pow25_le_of_mask hm0 hk0
    have hq1 : (25 : ℤ) ^ r1 ≤ x1 ^ r1 := pow25_le_of_mask hm1 hk1
    have hq2 : (25 : ℤ) ^ r2 ≤ x2 ^ r2 := pow25_le_of_mask hm2 hk2
    have hq3 : (25 : ℤ) ^ r3 ≤ x3 ^ r3 := pow25_le_of_mask hm3 hk3
    have hq4 : (25 : ℤ) ^ r4 ≤ x4 ^ r4 := pow25_le_of_mask hm4 hk4
    have hq5 : (25 : ℤ) ^ r5 ≤ x5 ^ r5 := pow25_le_of_mask hm5 hk5
    have h25_le : (25 : ℤ) ^ (r0 + r1 + r2 + r3 + r4 + r5) ≤ monProd x0 x1 x2 x3 x4 x5 r0 r1 r2 r3 r4 r5 := by
      unfold monProd
      have hp : (25 : ℤ) ^ (r0 + r1 + r2 + r3 + r4 + r5) =
                (25 : ℤ) ^ r0 * (25 : ℤ) ^ r1 * (25 : ℤ) ^ r2 * (25 : ℤ) ^ r3 * (25 : ℤ) ^ r4 * (25 : ℤ) ^ r5 := by
        simp only [pow_add]
      rw [hp]
      have s1 := mul_le_mul hq0 hq1 (pow_nonneg (by omega) _) (pow_nonneg (le_of_lt h0) _)
      have s2 := mul_le_mul s1 hq2 (pow_nonneg (by omega) _) (mul_nonneg (pow_nonneg (le_of_lt h0) _) (pow_nonneg (le_of_lt h1) _))
      have s3 := mul_le_mul s2 hq3 (pow_nonneg (by omega) _)
        (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt h0) _) (pow_nonneg (le_of_lt h1) _)) (pow_nonneg (le_of_lt h2) _))
      have s4 := mul_le_mul s3 hq4 (pow_nonneg (by omega) _)
        (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt h0) _) (pow_nonneg (le_of_lt h1) _)) (pow_nonneg (le_of_lt h2) _)) (pow_nonneg (le_of_lt h3) _))
      exact mul_le_mul s4 hq5 (pow_nonneg (by omega) _)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt h0) _) (pow_nonneg (le_of_lt h1) _)) (pow_nonneg (le_of_lt h2) _)) (pow_nonneg (le_of_lt h3) _)) (pow_nonneg (le_of_lt h4) _))
    have hc_int : (prodC (t :: ts) : ℤ) ≤ (25 : ℤ) ^ (r0 + r1 + r2 + r3 + r4 + r5) := by
      have hcast : ((25 ^ (r0 + r1 + r2 + r3 + r4 + r5) : ℕ) : ℤ) = (25 : ℤ) ^ (r0 + r1 + r2 + r3 + r4 + r5) := by
        push_cast; rfl
      rw [← hcast]
      exact Int.ofNat_le.mpr hcbound
    linarith

/-- Los 15 certificados exactos de Farkas monomial para la familia simplemente central en `c = 1`. -/
def certs_SC_15 : List (List MonTerm) := [
  -- cfg [1, -1, -1, -1, -1, -1] (tot_e=4, rhs=576)
  [⟨2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3⟩, ⟨1, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 4⟩, ⟨1, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, 1, 0, 4⟩, ⟨1, 0, 0, 0, 0, 4, 0, 1, 2, 1, 2, 0, 0, 4⟩],
  -- cfg [1, -1, -1, 1, -1, 1] (tot_e=10, rhs=256)
  [⟨2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2⟩, ⟨2, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4⟩, ⟨1, 0, 0, 0, 0, 4, 0, 1, 2, 1, 0, 0, 0, 4⟩],
  -- cfg [1, -1, 1, -1, 1, -1] (tot_e=4, rhs=576)
  [⟨2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3⟩, ⟨1, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 4⟩, ⟨1, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, 1, 0, 4⟩, ⟨1, 0, 0, 0, 0, 4, 0, 1, 2, 1, 2, 0, 0, 4⟩],
  -- cfg [1, 1, -1, -1, -1, 1] (tot_e=30, rhs=16777216)
  [⟨6, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2⟩, ⟨5, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4⟩, ⟨1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4⟩, ⟨3, 0, 0, 0, 0, 4, 0, 1, 0, 1, 2, 0, 0, 4⟩],
  -- cfg [1, 1, -1, 1, -1, -1] (tot_e=6, rhs=256)
  [⟨1, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4⟩, ⟨1, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, 2, 0, 4⟩, ⟨2, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0, 0, 0, 4⟩],
  -- cfg [1, 1, -1, 1, 1, -1] (tot_e=10, rhs=9216)
  [⟨2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3⟩, ⟨3, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4⟩, ⟨1, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, 2, 0, 4⟩, ⟨1, 0, 0, 0, 0, 4, 0, 1, 2, 1, 2, 0, 0, 4⟩],
  -- cfg [1, 1, 1, 1, -1, -1] (tot_e=10, rhs=9216)
  [⟨2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3⟩, ⟨1, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4⟩, ⟨3, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4⟩, ⟨1, 0, 0, 0, 0, 4, 0, 1, 2, 1, 2, 0, 0, 4⟩],
  -- cfg [2, -1, -1, -1, -1, -1] (tot_e=5, rhs=1048576)
  [⟨6, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2⟩, ⟨2, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 4⟩, ⟨2, 0, 0, 4, 0, 0, 0, 1, 2, 0, 0, 2, 0, 4⟩, ⟨3, 0, 0, 0, 0, 4, 0, 1, 0, 2, 2, 0, 0, 4⟩],
  -- cfg [2, -1, -1, 1, -1, 1] (tot_e=11, rhs=16384)
  [⟨4, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2⟩, ⟨1, 0, 0, 4, 0, 0, 0, 1, 2, 0, 0, 2, 0, 4⟩, ⟨2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4⟩, ⟨2, 0, 0, 0, 0, 4, 0, 1, 0, 2, 2, 0, 0, 4⟩],
  -- cfg [2, -1, 1, -1, 1, -1] (tot_e=20, rhs=16777216)
  [⟨8, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2⟩, ⟨4, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 4⟩, ⟨1, 0, 0, 4, 0, 0, 0, 1, 2, 0, 0, 0, 0, 4⟩, ⟨3, 0, 0, 0, 0, 4, 0, 1, 2, 0, 0, 0, 0, 4⟩],
  -- cfg [2, -1, 1, -1, 1, 1] (tot_e=2, rhs=6)
  [⟨1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2⟩, ⟨1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 3⟩],
  -- cfg [2, 1, -1, -1, -1, 1] (tot_e=7, rhs=576)
  [⟨2, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3⟩, ⟨2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4⟩, ⟨1, 0, 0, 0, 0, 4, 0, 1, 2, 2, 2, 0, 0, 4⟩],
  -- cfg [2, 1, -1, -1, 1, 1] (tot_e=7, rhs=576)
  [⟨2, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3⟩, ⟨2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4⟩, ⟨1, 0, 0, 0, 0, 4, 0, 1, 2, 2, 2, 0, 0, 4⟩],
  -- cfg [2, 1, -1, 1, 1, -1] (tot_e=7, rhs=5184)
  [⟨2, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 9⟩, ⟨2, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4⟩, ⟨1, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, 2, 0, 4⟩],
  -- cfg [2, 1, 1, 1, -1, -1] (tot_e=23, rhs=262144)
  [⟨2, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4⟩, ⟨6, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4⟩, ⟨1, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 4⟩]
]

/-- **Teorema #1270 de MILO (`cierres_15_simplemente_central_c1`)**:
    15 nuevos cierres incondicionales en `c = 1` simplemente central (`34/64 → 49/64`, `15/64` abiertas),
    válidos para todos `F, P1, G, Q1, W ≥ 25`. -/
theorem cierres_15_simplemente_central_c1 :
    certs_SC_15.length = 15 ∧
    ∀ cert ∈ certs_SC_15, ∀ F P1 G Q1 W : ℤ,
      25 ≤ F → 25 ≤ P1 → 25 ≤ G → 25 ≤ Q1 → 25 ≤ W →
      (∀ t ∈ cert, holdsTerm F P1 G Q1 W 1 t) → False := by
  refine ⟨by decide, ?_⟩
  have hvalid : certs_SC_15.all (fun c => certValid c true true true true true false) = true := by
    decide
  intro cert hmem F P1 G Q1 W hF hP1 hG hQ1 hW hholds
  have hv : certValid cert true true true true true false = true :=
    List.all_eq_true.mp hvalid cert hmem
  exact contradiccion_farkas_monomial cert true true true true true false F P1 G Q1 W 1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun _ => hF) (fun _ => hP1) (fun _ => hG) (fun _ => hQ1) (fun _ => hW) (fun h => by cases h)
    hv hholds

#print axioms cierres_15_simplemente_central_c1

end CuadradosMagicos3x3.Nivel3.Seccion8_90
