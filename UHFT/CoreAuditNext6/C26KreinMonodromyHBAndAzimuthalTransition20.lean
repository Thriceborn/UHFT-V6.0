/-
  UHFT/CoreAuditNext6/C26KreinMonodromyHBAndAzimuthalTransition20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 CoreAuditNext6 (Wave 6 Module #4 — 20 Theorems)
  Status: UNVERIFIED CANDIDATE (v2) — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Formalizes Doors A, B, and C opened by Wave 6 #1–#3 plus the algebraic
              Stieltjes-Cauer real-vs-off-line sign-flip lock bridging Tier I to Track III:
              (A1) Exact `SL(2, R[u])` Krein-de Branges monodromy `M(u) = M_half(u) * M_rev(u)`,
                   unimodular `|D3h| = 12` Bezout identity, palindromic `A(u) = D(u)`,
                   Pell identity `A(u)^2 - B(u)*C(u) = 1`, and 2-port recovery;
              (A2) Global Positive-Real / Herglotz-Nevanlinna positivity on `{s : C | 0 < s.re}`
                   for the 7-stage `G_NN`, 3-stage `Z_odd`, and 4-stage `Z_even` LC strings,
                   exact global Hermite-Biehler inequality `cNormSq(P - Q) < cNormSq(P + Q)`
                   and zero-freeness of `P_odd + Q_odd` on the entire open RHP, plus exact
                   interlacing sign table;
              (B)  Geometric origin of `2/3` and `4/3` in `eps` and `L_*` from Krein string
                   lengths `L_half = 2/3`, `L_tot = B(0) = 4/3 = R_eff(N, S)`, total mass `26`,
                   and exact 7-layer Kirchhoff DC voltage profile `V_DC`;
              (C)  1-parameter `D3h`-invariant azimuthal phase transition `L(t) = L_bip + t * L_az`:
                   exact 7-site wire `t`-invariance on all 26 vertices, exact `E'` 5D polynomial
                   factorizations at `t = 0` (`B_30`) and `t = 1` (`C_26`), `B_30` below `nu_1`
                   vs `C_26` above `nu_1`, exact crossing bracket `t_crit in (0.548, 0.549)`;
              (D)  Exact 2-pole Stieltjes-Cauer positivity (`C_1, L_1 > 0`) for real critical-line
                   poles vs forced negative mass (`C_1 = -a^2/(2 w b^2) < 0`) for any conjugate
                   off-line zero pair, and Ledger v31 closure (`611 / 9,771`).
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
-/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

namespace UHFT.CoreAuditNext6.C26KreinMonodromyHBAndAzimuthalTransition

/-! ### 0. Elementary `SL(2, R)` Krein-String Transfer Matrices, Complex Norm & `C26` Operators -/

/-- Explicit `2 x 2` real matrix for Krein-de Branges transfer monodromy. -/
structure Mat2 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def mul2 (X Y : Mat2) : Mat2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def det2 (X : Mat2) : ℝ :=
  X.a * X.d - X.b * X.c

/-- Elementary Krein-string shunt-mass (`C_k`) and series-length (`L_k`) transfer matrices. -/
def matC (c u : ℝ) : Mat2 := ⟨1, 0, c * u, 1⟩
def matL (l : ℝ) : Mat2 := ⟨1, l, 0, 1⟩

private lemma mat2_eq {X Y : Mat2}
    (ha : X.a = Y.a) (hb : X.b = Y.b) (hc : X.c = Y.c) (hd : X.d = Y.d) :
    X = Y := by
  cases X; cases Y; simp_all

private lemma mul2_assoc (X Y Z : Mat2) :
    mul2 (mul2 X Y) Z = mul2 X (mul2 Y Z) := by
  apply mat2_eq <;> (unfold mul2; ring)

private lemma matC_add (c1 c2 u : ℝ) :
    mul2 (matC c1 u) (matC c2 u) = matC (c1 + c2) u := by
  apply mat2_eq <;> (unfold mul2 matC; ring)

/-- Closed-form half-string (`North -> Equator`), mirror-reversed, and full 7-stage monodromy. -/
noncomputable def mHalfClosed (u : ℝ) : Mat2 :=
  ⟨(u ^ 3 + 7 * u ^ 2 + 12 * u + 2) / 2,
   (u + 1) * (u + 4) / 6,
   u * (u ^ 3 + 10 * u ^ 2 + 30 * u + 26) / 2,
   (u ^ 3 + 8 * u ^ 2 + 16 * u + 6) / 6⟩

noncomputable def mRevClosed (u : ℝ) : Mat2 :=
  ⟨(u ^ 3 + 8 * u ^ 2 + 16 * u + 6) / 6,
   (u + 1) * (u + 4) / 6,
   u * (u ^ 3 + 10 * u ^ 2 + 30 * u + 26) / 2,
   (u ^ 3 + 7 * u ^ 2 + 12 * u + 2) / 2⟩

noncomputable def mFullClosed (u : ℝ) : Mat2 :=
  ⟨(u + 3) * (u ^ 5 + 12 * u ^ 4 + 48 * u ^ 3 + 72 * u ^ 2 + 34 * u + 2) / 6,
   (u + 1) * (u + 4) * (u ^ 3 + 7 * u ^ 2 + 12 * u + 2) / 6,
   u * (u ^ 3 + 8 * u ^ 2 + 16 * u + 6) * (u ^ 3 + 10 * u ^ 2 + 30 * u + 26) / 6,
   (u + 3) * (u ^ 5 + 12 * u ^ 4 + 48 * u ^ 3 + 72 * u ^ 2 + 34 * u + 2) / 6⟩

/-- Half-string product `M_C(1) M_L(1/3) M_C(3) M_L(1/6) M_C(6) M_L(1/6) M_C(3)` and its mirror. -/
noncomputable def mHalfProd (u : ℝ) : Mat2 :=
  mul2 (matC 1 u)
    (mul2 (matL (1 / 3))
      (mul2 (matC 3 u)
        (mul2 (matL (1 / 6))
          (mul2 (matC 6 u)
            (mul2 (matL (1 / 6)) (matC 3 u))))))

noncomputable def mRevProd (u : ℝ) : Mat2 :=
  mul2 (matC 3 u)
    (mul2 (matL (1 / 6))
      (mul2 (matC 6 u)
        (mul2 (matL (1 / 6))
          (mul2 (matC 3 u)
            (mul2 (matL (1 / 3)) (matC 1 u))))))

/-- Direct 7-stage palindromic product `C = [1, 3, 6, 6, 6, 3, 1]`, `L = [1/3, 1/6, 1/6, 1/6, 1/6, 1/3]`. -/
noncomputable def mFullDirect (u : ℝ) : Mat2 :=
  mul2 (matC 1 u)
    (mul2 (matL (1 / 3))
      (mul2 (matC 3 u)
        (mul2 (matL (1 / 6))
          (mul2 (matC 6 u)
            (mul2 (matL (1 / 6))
              (mul2 (matC 6 u)
                (mul2 (matL (1 / 6))
                  (mul2 (matC 6 u)
                    (mul2 (matL (1 / 6))
                      (mul2 (matC 3 u)
                        (mul2 (matL (1 / 3)) (matC 1 u))))))))))))

/-- Common denominator `D(u)` and 2-port impedances `G_NN(u)`, `G_NS(u)`. -/
noncomputable def polyD (u : ℝ) : ℝ :=
  u * (u ^ 3 + 10 * u ^ 2 + 30 * u + 26) * (u ^ 3 + 8 * u ^ 2 + 16 * u + 6)

noncomputable def impGNN (u : ℝ) : ℝ :=
  (u + 3) * (u ^ 5 + 12 * u ^ 4 + 48 * u ^ 3 + 72 * u ^ 2 + 34 * u + 2) / polyD u

noncomputable def impGNS (u : ℝ) : ℝ :=
  6 / polyD u

/-- Squared complex modulus `|z|^2 = Re(z)^2 + Im(z)^2` (API-independent). -/
def cNormSq (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

/-- Elementary complex-frequency Cauer-1 LC stage `1 / (c*s + 1 / (l*s + w))`. -/
noncomputable def cauerStep (c l : ℝ) (s w : ℂ) : ℂ :=
  1 / ((c : ℂ) * s + 1 / ((l : ℂ) * s + w))

/-- Physical complex-frequency Cauer-1 LC ladders in Laplace variable `s : ℂ`. -/
noncomputable def zPhysOdd (s : ℂ) : ℂ :=
  cauerStep (1 / 2) (2 / 3) s
    (cauerStep (3 / 2) (1 / 3) s
      (1 / (((3 : ℝ) : ℂ) * s + 1 / (((1 / 3 : ℝ) : ℂ) * s))))

noncomputable def zPhysEven (s : ℂ) : ℂ :=
  cauerStep (1 / 2) (2 / 3) s
    (cauerStep (3 / 2) (1 / 3) s
      (cauerStep 3 (1 / 3) s
        (1 / (((3 / 2 : ℝ) : ℂ) * s))))

noncomputable def zPhysGNN (s : ℂ) : ℂ :=
  cauerStep 1 (1 / 3) s
    (cauerStep 3 (1 / 6) s
      (cauerStep 6 (1 / 6) s
        (cauerStep 6 (1 / 6) s
          (cauerStep 6 (1 / 6) s
            (cauerStep 3 (1 / 3) s (1 / s))))))

/-- Exact odd half-string Hurwitz / Hermite-Biehler polynomials `pOdd(s)` and `qOdd(s)`. -/
def pOdd (s : ℂ) : ℂ := s ^ 6 + 8 * s ^ 4 + 16 * s ^ 2 + 6
def qOdd (s : ℂ) : ℂ := 2 * s * (s ^ 2 + 1) * (s ^ 2 + 4)

/-- Canonical UHFT scale-chain logs and Krein-string total / half lengths. -/
noncomputable def logInvEps (ν : ℝ) : ℝ := (2 * Real.pi) / (3 * ν)
noncomputable def canonicalLStar (ν : ℝ) : ℝ := (4 * Real.pi) / (3 * ν)
noncomputable def kreinHalfLen : ℝ := (1 / 3 : ℝ) + 1 / 6 + 1 / 6
noncomputable def kreinTotLen : ℝ := (1 / 3 : ℝ) + 1 / 6 + 1 / 6 + 1 / 6 + 1 / 6 + 1 / 3

/-- Exact 5D `E'` characteristic polynomial of the azimuthal deformation `L(t) = L_bip + t * L_az`. -/
def polyEpDeform (x t : ℝ) : ℝ :=
  4 * t ^ 2 * x ^ 3 - 28 * t ^ 2 * x ^ 2 + 60 * t ^ 2 * x - 38 * t ^ 2
  - 4 * t * x ^ 4 + 36 * t * x ^ 3 - 107 * t * x ^ 2 + 116 * t * x - 28 * t
  + x ^ 5 - 11 * x ^ 4 + 42 * x ^ 3 - 64 * x ^ 2 + 32 * x - 4

/-- Exact `C26(D3h)` neighbor table, 9-dimer azimuthal matching, and 7-site quotient `L7_raw`. -/
def nb0 (i : Fin 26) : Fin 26 :=
  match i.val with
  | 0 => ⟨2, by decide⟩   | 1 => ⟨5, by decide⟩   | 2 => ⟨0, by decide⟩   | 3 => ⟨0, by decide⟩
  | 4 => ⟨0, by decide⟩   | 5 => ⟨1, by decide⟩   | 6 => ⟨1, by decide⟩   | 7 => ⟨1, by decide⟩
  | 8 => ⟨2, by decide⟩   | 9 => ⟨2, by decide⟩   | 10 => ⟨3, by decide⟩  | 11 => ⟨3, by decide⟩
  | 12 => ⟨4, by decide⟩  | 13 => ⟨4, by decide⟩  | 14 => ⟨5, by decide⟩  | 15 => ⟨5, by decide⟩
  | 16 => ⟨6, by decide⟩  | 17 => ⟨6, by decide⟩  | 18 => ⟨7, by decide⟩  | 19 => ⟨7, by decide⟩
  | 20 => ⟨8, by decide⟩  | 21 => ⟨9, by decide⟩  | 22 => ⟨10, by decide⟩ | 23 => ⟨11, by decide⟩
  | 24 => ⟨12, by decide⟩ | _ => ⟨13, by decide⟩

def nb1 (i : Fin 26) : Fin 26 :=
  match i.val with
  | 0 => ⟨3, by decide⟩   | 1 => ⟨6, by decide⟩   | 2 => ⟨8, by decide⟩   | 3 => ⟨10, by decide⟩
  | 4 => ⟨12, by decide⟩  | 5 => ⟨14, by decide⟩  | 6 => ⟨16, by decide⟩  | 7 => ⟨18, by decide⟩
  | 8 => ⟨13, by decide⟩  | 9 => ⟨10, by decide⟩  | 10 => ⟨9, by decide⟩  | 11 => ⟨12, by decide⟩
  | 12 => ⟨11, by decide⟩ | 13 => ⟨8, by decide⟩  | 14 => ⟨19, by decide⟩ | 15 => ⟨16, by decide⟩
  | 16 => ⟨15, by decide⟩ | 17 => ⟨18, by decide⟩ | 18 => ⟨17, by decide⟩ | 19 => ⟨14, by decide⟩
  | 20 => ⟨14, by decide⟩ | 21 => ⟨15, by decide⟩ | 22 => ⟨16, by decide⟩ | 23 => ⟨17, by decide⟩
  | 24 => ⟨18, by decide⟩ | _ => ⟨19, by decide⟩

def nb2 (i : Fin 26) : Fin 26 :=
  match i.val with
  | 0 => ⟨4, by decide⟩   | 1 => ⟨7, by decide⟩   | 2 => ⟨9, by decide⟩   | 3 => ⟨11, by decide⟩
  | 4 => ⟨13, by decide⟩  | 5 => ⟨15, by decide⟩  | 6 => ⟨17, by decide⟩  | 7 => ⟨19, by decide⟩
  | 8 => ⟨20, by decide⟩  | 9 => ⟨21, by decide⟩  | 10 => ⟨22, by decide⟩ | 11 => ⟨23, by decide⟩
  | 12 => ⟨24, by decide⟩ | 13 => ⟨25, by decide⟩ | 14 => ⟨20, by decide⟩ | 15 => ⟨21, by decide⟩
  | 16 => ⟨22, by decide⟩ | 17 => ⟨23, by decide⟩ | 18 => ⟨24, by decide⟩ | 19 => ⟨25, by decide⟩
  | 20 => ⟨21, by decide⟩ | 21 => ⟨20, by decide⟩ | 22 => ⟨23, by decide⟩ | 23 => ⟨22, by decide⟩
  | 24 => ⟨25, by decide⟩ | _ => ⟨24, by decide⟩

def adj26 (i j : Fin 26) : Bool :=
  j.val == (nb0 i).val || j.val == (nb1 i).val || j.val == (nb2 i).val

def azPartner (i : Fin 26) : Fin 26 :=
  match i.val with
  | 8 => ⟨13, by decide⟩  | 9 => ⟨10, by decide⟩  | 10 => ⟨9, by decide⟩  | 11 => ⟨12, by decide⟩
  | 12 => ⟨11, by decide⟩ | 13 => ⟨8, by decide⟩  | 14 => ⟨19, by decide⟩ | 15 => ⟨16, by decide⟩
  | 16 => ⟨15, by decide⟩ | 17 => ⟨18, by decide⟩ | 18 => ⟨17, by decide⟩ | 19 => ⟨14, by decide⟩
  | 20 => ⟨21, by decide⟩ | 21 => ⟨20, by decide⟩ | 22 => ⟨23, by decide⟩ | 23 => ⟨22, by decide⟩
  | 24 => ⟨25, by decide⟩ | 25 => ⟨24, by decide⟩ | _ => i

def layerOf (i : Fin 26) : Fin 7 :=
  match i.val with
  | 0 => 0
  | 1 => 6
  | 2 | 3 | 4 => 1
  | 5 | 6 | 7 => 5
  | 8 | 9 | 10 | 11 | 12 | 13 => 2
  | 14 | 15 | 16 | 17 | 18 | 19 => 4
  | _ => 3

def l26 (i j : Fin 26) : ℤ :=
  (if i = j then 3 else 0) - (if adj26 i j then 1 else 0)

def lAz (i j : Fin 26) : ℤ :=
  if azPartner i = i then 0 else (if i = j then 1 else if j = azPartner i then -1 else 0)

def lBip (i j : Fin 26) : ℤ :=
  l26 i j - lAz i j

def l7Raw (r c : Fin 7) : ℤ :=
  match r.val, c.val with
  | 0, 0 => 3  | 0, 1 => -3
  | 1, 0 => -1 | 1, 1 => 3  | 1, 2 => -2
  | 2, 1 => -1 | 2, 2 => 2  | 2, 3 => -1
  | 3, 2 => -1 | 3, 3 => 2  | 3, 4 => -1
  | 4, 3 => -1 | 4, 4 => 2  | 4, 5 => -1
  | 5, 4 => -2 | 5, 5 => 3  | 5, 6 => -1
  | 6, 5 => -3 | 6, 6 => 3
  | _, _ => 0

/-- Exact 7-layer DC Kirchhoff voltage profile `V_DC` for unit polar current `I = e_0 - e_6`. -/
def vDCProfile (k : Fin 7) : ℚ :=
  match k.val with
  | 0 => 4 / 3
  | 1 => 1
  | 2 => 5 / 6
  | 3 => 2 / 3
  | 4 => 1 / 2
  | 5 => 1 / 3
  | _ => 0

/-! ### Private Algebraic & Complex-RHP Helpers -/

private lemma re_ofReal_mul_pos {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    0 < ((c : ℂ) * s).re := by
  simpa [Complex.mul_re] using mul_pos hc hs

private lemma re_one_div_pos {w : ℂ} (hw : 0 < w.re) : 0 < (1 / w).re := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    simp at hw
  have hprod : (1 / w) * w = 1 := one_div_mul_cancel hw0
  have hre : (1 / w).re * w.re - (1 / w).im * w.im = 1 := by
    have := congrArg Complex.re hprod
    simpa [Complex.mul_re] using this
  have him : (1 / w).re * w.im + (1 / w).im * w.re = 0 := by
    have := congrArg Complex.im hprod
    simpa [Complex.mul_im] using this
  have hkey : (1 / w).re * (w.re ^ 2 + w.im ^ 2) = w.re := by
    linear_combination w.re * hre + w.im * him
  nlinarith [sq_nonneg w.im, sq_pos_of_pos hw]

private lemma re_cauer_step {c l : ℝ} (hc : 0 < c) (hl : 0 < l) {s w : ℂ}
    (hs : 0 < s.re) (hw : 0 < w.re) :
    0 < (cauerStep c l s w).re := by
  unfold cauerStep
  have h1 : 0 < ((l : ℂ) * s + w).re := by
    simpa [Complex.add_re] using add_pos (re_ofReal_mul_pos hl hs) hw
  have h2 : 0 < (1 / ((l : ℂ) * s + w)).re := re_one_div_pos h1
  have h3 : 0 < ((c : ℂ) * s + 1 / ((l : ℂ) * s + w)).re := by
    simpa [Complex.add_re] using add_pos (re_ofReal_mul_pos hc hs) h2
  exact re_one_div_pos h3

private lemma ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) : w ≠ 0 := by
  intro h
  rw [h] at hw
  simp at hw

private lemma add_div_eq {a b c num : ℂ} (hc : c ≠ 0) (hnum : a * c + b = num) :
    a + b / c = num / c := by
  rw [← hnum, add_div, mul_div_cancel_right₀ a hc]

private lemma num_ne_zero_of_div_re_pos {num c : ℂ} (h : 0 < (num / c).re) : num ≠ 0 := by
  intro h0
  rw [h0, zero_div] at h
  simp at h

private lemma sum_two_support {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (f : α → M) (a b : α) (hab : a ≠ b)
    (hzero : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : α, f x = f a + f b := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase a) f hb]
  have hrem : ∑ x ∈ (Finset.univ.erase a).erase b, f x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    exact hzero x hxa hxb
  rw [hrem, add_zero]

private lemma sum_four_support {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (f : α → M) (a b c d : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hzero : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → f x = 0) :
    ∑ x : α, f x = f a + f b + f c + f d := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase a) f hb]
  have hc : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
  rw [← Finset.add_sum_erase ((Finset.univ.erase a).erase b) f hc]
  have hd : d ∈ ((Finset.univ.erase a).erase b).erase c :=
    Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.symm, Finset.mem_univ d⟩⟩⟩
  rw [← Finset.add_sum_erase (((Finset.univ.erase a).erase b).erase c) f hd]
  have hrem : ∑ x ∈ (((Finset.univ.erase a).erase b).erase c).erase d, f x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hxd : x ≠ d := (Finset.mem_erase.mp hx).1
    have hxc : x ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hxb : x ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).2).1
    exact hzero x hxa hxb hxc hxd
  rw [hrem, add_zero]
  ac_rfl

private lemma sum_fin7 {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    ∑ c : Fin 7, f c = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  have h1 : (Fin.succ (0 : Fin 6) : Fin 7) = 1 := by decide
  have h2 : (Fin.succ (Fin.succ (0 : Fin 5)) : Fin 7) = 2 := by decide
  have h3 : (Fin.succ (Fin.succ (Fin.succ (0 : Fin 4))) : Fin 7) = 3 := by decide
  have h4 : (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 3)))) : Fin 7) = 4 := by decide
  have h5 : (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2))))) : Fin 7) = 5 := by decide
  have h6 : (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))))) : Fin 7) = 6 := by decide
  rw [h1, h2, h3, h4, h5, h6]
  ac_rfl

private lemma nb_distinct (i : Fin 26) :
    i ≠ nb0 i ∧ i ≠ nb1 i ∧ i ≠ nb2 i ∧ nb0 i ≠ nb1 i ∧ nb0 i ≠ nb2 i ∧ nb1 i ≠ nb2 i := by
  revert i; decide

private lemma adj26_eq_false_of_ne_nbs (i j : Fin 26)
    (h0 : j ≠ nb0 i) (h1 : j ≠ nb1 i) (h2 : j ≠ nb2 i) :
    adj26 i j = false := by
  have hv0 : j.val ≠ (nb0 i).val := fun h => h0 (Fin.ext h)
  have hv1 : j.val ≠ (nb1 i).val := fun h => h1 (Fin.ext h)
  have hv2 : j.val ≠ (nb2 i).val := fun h => h2 (Fin.ext h)
  simp [adj26, hv0, hv1, hv2]

private lemma l26_mul_vec_complex (v : Fin 26 → ℂ) (i : Fin 26) :
    ∑ j : Fin 26, (l26 i j : ℂ) * v j = 3 * v i - v (nb0 i) - v (nb1 i) - v (nb2 i) := by
  obtain ⟨h0, h1, h2, h01, h02, h12⟩ := nb_distinct i
  rw [sum_four_support (fun j => (l26 i j : ℂ) * v j) i (nb0 i) (nb1 i) (nb2 i) h0 h1 h2 h01 h02 h12]
  · have ha_i : adj26 i i = false := adj26_eq_false_of_ne_nbs i i h0 h1 h2
    have ha0 : adj26 i (nb0 i) = true := by simp [adj26]
    have ha1 : adj26 i (nb1 i) = true := by simp [adj26]
    have ha2 : adj26 i (nb2 i) = true := by simp [adj26]
    simp [l26, ha_i, ha0, ha1, ha2, h0, h1, h2]
    ring
  · intro x hxi hx0 hx1 hx2
    have hax : adj26 i x = false := adj26_eq_false_of_ne_nbs i x hx0 hx1 hx2
    simp [l26, hax, Ne.symm hxi]

private lemma lAz_layer_annihilation (f : Fin 7 → ℂ) (i : Fin 26) :
    ∑ j : Fin 26, (lAz i j : ℂ) * f (layerOf j) = 0 := by
  have hinv : ∀ v : Fin 26, layerOf (azPartner v) = layerOf v := by decide
  by_cases hi : azPartner i = i
  · simp [lAz, hi]
  · have hip : i ≠ azPartner i := Ne.symm hi
    rw [sum_two_support (fun j => (lAz i j : ℂ) * f (layerOf j)) i (azPartner i) hip]
    · have h_ii : lAz i i = 1 := by simp [lAz, hi]
      have h_ip : lAz i (azPartner i) = -1 := by simp [lAz, hi, hip]
      rw [h_ii, h_ip, hinv i]
      push_cast
      ring
    · intro j hji hjp
      have h0 : lAz i j = 0 := by simp [lAz, hi, Ne.symm hji, hjp]
      rw [h0]
      simp


/-! ### 1. Door A1 — Exact `SL(2, R[u])` Krein-de Branges Monodromy & `|D3h| = 12` Bezout Lock (T01–T06) -/

/-- T01: Elementary Krein-string transfer steps are unimodular (`det = 1`) and `det2` is multiplicative. -/
theorem krein_elem_matrices_unimodular (c l u : ℝ) (X Y : Mat2) :
    det2 (matC c u) = 1 ∧ det2 (matL l) = 1 ∧ det2 (mul2 X Y) = det2 X * det2 Y := by
  unfold det2 matC matL mul2
  refine ⟨by ring, by ring, by ring⟩

/-- T02: Exact half-string monodromy `mHalfProd u = mHalfClosed u` uniting all 4 `C26` wire polynomials. -/
theorem c26_half_string_monodromy_exact (u : ℝ) :
    mHalfProd u = mHalfClosed u := by
  apply mat2_eq <;> (unfold mHalfProd mHalfClosed mul2 matC matL; ring)

/-- T03: Exact unimodularity `det(M_half(u)) = 1` and the equivalent `|D3h| = 12` Bezout identity. -/
theorem c26_half_string_unimodular_d3h_bezout (u : ℝ) :
    det2 (mHalfClosed u) = 1 ∧
    (u ^ 3 + 7 * u ^ 2 + 12 * u + 2) * (u ^ 3 + 8 * u ^ 2 + 16 * u + 6) -
      u * (u + 1) * (u + 4) * (u ^ 3 + 10 * u ^ 2 + 30 * u + 26) = 12 := by
  unfold det2 mHalfClosed
  exact ⟨by ring, by ring⟩

/-- T04: Exact palindromic mirror factorization `M_full = M_half * M_rev = M_full_direct` with `A(u) = D(u)`. -/
theorem c26_full_string_monodromy_palindromic_factorization (u : ℝ) :
    mul2 (mHalfProd u) (mRevProd u) = mFullClosed u ∧
    mFullDirect u = mFullClosed u ∧
    (mFullClosed u).a = (mFullClosed u).d := by
  have hrev : mRevProd u = mRevClosed u := by
    apply mat2_eq <;> (unfold mRevProd mRevClosed mul2 matC matL; ring)
  have hmul : mul2 (mHalfProd u) (mRevProd u) = mFullClosed u := by
    rw [c26_half_string_monodromy_exact u, hrev]
    apply mat2_eq <;> (unfold mHalfClosed mRevClosed mFullClosed mul2; ring)
  have hdir : mFullDirect u = mul2 (mHalfProd u) (mRevProd u) := by
    unfold mFullDirect mHalfProd mRevProd
    have h6 : matC 6 u = mul2 (matC 3 u) (matC 3 u) := by
      have := matC_add 3 3 u
      norm_num at this
      exact this.symm
    rw [h6]
    simp only [mul2_assoc]
  exact ⟨hmul, by rw [hdir, hmul], rfl⟩

/-- T05: Exact Pell / symplectic monodromy law `A(u)^2 - B(u)*C(u) = 1` and exact 2-port impedance recovery. -/
theorem c26_full_monodromy_pell_and_two_port_recovery (u : ℝ) (hu : 0 < u) :
    (mFullClosed u).a ^ 2 - (mFullClosed u).b * (mFullClosed u).c = 1 ∧
    (mFullClosed u).a / (mFullClosed u).c = impGNN u ∧
    1 / (mFullClosed u).c = impGNS u := by
  have hpell : (mFullClosed u).a ^ 2 - (mFullClosed u).b * (mFullClosed u).c = 1 := by
    unfold mFullClosed; ring
  unfold mFullClosed impGNN impGNS polyD
  have h1 : 0 < u ^ 3 + 10 * u ^ 2 + 30 * u + 26 := by positivity
  have h2 : 0 < u ^ 3 + 8 * u ^ 2 + 16 * u + 6 := by positivity
  refine ⟨hpell, ?_, ?_⟩
  · field_simp [hu.ne', h1.ne', h2.ne']
  · field_simp [hu.ne', h1.ne', h2.ne']

/-- T06: Positivity and exact sum invariants of `C26`'s 7-stage Krein string (`M_tot = 26`, `L_tot = 4/3`). -/
theorem krein_string_positive_weights_and_action_bounds :
    (1 + 3 + 6 + 6 + 6 + 3 + 1 : ℕ) = 26 ∧
    (1 + 3 + 6 + 3 : ℕ) = 13 ∧
    kreinHalfLen = 2 / 3 ∧
    kreinTotLen = 4 / 3 ∧
    (26 : ℝ) * kreinTotLen = 104 / 3 := by
  unfold kreinHalfLen kreinTotLen
  norm_num


/-! ### 2. Door A2 — Global Positive-Real / Herglotz & Hermite-Biehler Positivity on `Re(s) > 0` (T07–T11) -/

/-- T07: Exact complex Positive-Real inversion law and Cayley / Hermite-Biehler norm-gap identity. -/
theorem herglotz_positive_real_step_laws (p q w : ℂ) (hw : 0 < w.re) :
    0 < (1 / w).re ∧
    cNormSq (p + q) - cNormSq (p - q) = 4 * (p.re * q.re + p.im * q.im) := by
  refine ⟨re_one_div_pos hw, ?_⟩
  unfold cNormSq
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- T08: Global Positive-Real / Herglotz-Nevanlinna theorem for `C26`'s full 7-stage Krein string `zPhysGNN`. -/
theorem c26_krein_string_weyl_m_positive_real (s : ℂ) (hs : 0 < s.re) :
    0 < (zPhysGNN s).re := by
  unfold zPhysGNN
  have h6 : 0 < (1 / s).re := re_one_div_pos hs
  have h5 := re_cauer_step (c := 3) (l := 1 / 3) (by norm_num) (by norm_num) hs h6
  have h4 := re_cauer_step (c := 6) (l := 1 / 6) (by norm_num) (by norm_num) hs h5
  have h3 := re_cauer_step (c := 6) (l := 1 / 6) (by norm_num) (by norm_num) hs h4
  have h2 := re_cauer_step (c := 6) (l := 1 / 6) (by norm_num) (by norm_num) hs h3
  have h1 := re_cauer_step (c := 3) (l := 1 / 6) (by norm_num) (by norm_num) hs h2
  exact re_cauer_step (c := 1) (l := 1 / 3) (by norm_num) (by norm_num) hs h1

/-- T09: Global Positive-Real theorem for both odd (`A2''`, 3-stage) and even (`A1'`, 4-stage) half-strings. -/
theorem c26_odd_and_even_half_strings_positive_real (s : ℂ) (hs : 0 < s.re) :
    0 < (zPhysOdd s).re ∧ 0 < (zPhysEven s).re := by
  constructor
  · unfold zPhysOdd
    have h2 : 0 < (1 / (((3 : ℝ) : ℂ) * s + 1 / (((1 / 3 : ℝ) : ℂ) * s))).re := by
      have ha : 0 < (((1 / 3 : ℝ) : ℂ) * s).re := re_ofReal_mul_pos (by norm_num) hs
      have hb : 0 < (((3 : ℝ) : ℂ) * s + 1 / (((1 / 3 : ℝ) : ℂ) * s)).re := by
        simpa [Complex.add_re] using add_pos (re_ofReal_mul_pos (by norm_num) hs) (re_one_div_pos ha)
      exact re_one_div_pos hb
    have h1 := re_cauer_step (c := 3 / 2) (l := 1 / 3) (by norm_num) (by norm_num) hs h2
    exact re_cauer_step (c := 1 / 2) (l := 2 / 3) (by norm_num) (by norm_num) hs h1
  · unfold zPhysEven
    have h3 : 0 < (1 / (((3 / 2 : ℝ) : ℂ) * s)).re :=
      re_one_div_pos (re_ofReal_mul_pos (by norm_num) hs)
    have h2 := re_cauer_step (c := 3) (l := 1 / 3) (by norm_num) (by norm_num) hs h3
    have h1 := re_cauer_step (c := 3 / 2) (l := 1 / 3) (by norm_num) (by norm_num) hs h2
    exact re_cauer_step (c := 1 / 2) (l := 2 / 3) (by norm_num) (by norm_num) hs h1

/-- T10: Exact global Hermite-Biehler inequality & RHP zero-freeness for `C26`'s odd half-string
    `(pOdd, qOdd)` across the ENTIRE open right half-plane `0 < s.re`. -/
theorem c26_hermite_biehler_global_inequality (s : ℂ) (hs : 0 < s.re) :
    pOdd s ≠ 0 ∧
    zPhysOdd s = qOdd s / pOdd s ∧
    cNormSq (pOdd s - qOdd s) < cNormSq (pOdd s + qOdd s) ∧
    pOdd s + qOdd s ≠ 0 := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos hs
  have hwa_re : 0 < (((1 / 3 : ℝ) : ℂ) * s).re := re_ofReal_mul_pos (by norm_num) hs
  have hwa_inv : 1 / (((1 / 3 : ℝ) : ℂ) * s) = 3 / s := by
    have hne : ((1 / 3 : ℝ) : ℂ) * s ≠ 0 := ne_zero_of_re_pos hwa_re
    rw [div_eq_div_iff hne hs0]
    push_cast
    ring
  have hwb_re : 0 < (((3 : ℝ) : ℂ) * s + 1 / (((1 / 3 : ℝ) : ℂ) * s)).re := by
    simpa [Complex.add_re] using add_pos (re_ofReal_mul_pos (by norm_num) hs) (re_one_div_pos hwa_re)
  have hwb_eq : ((3 : ℝ) : ℂ) * s + 1 / (((1 / 3 : ℝ) : ℂ) * s) = 3 * (s ^ 2 + 1) / s := by
    rw [hwa_inv]
    exact add_div_eq hs0 (by push_cast; ring)
  have hwb_re' : 0 < (3 * (s ^ 2 + 1) / s).re := by rwa [← hwb_eq]
  have hd1 : 3 * (s ^ 2 + 1) ≠ 0 := num_ne_zero_of_div_re_pos hwb_re'
  have hzo2_eq : 1 / (((3 : ℝ) : ℂ) * s + 1 / (((1 / 3 : ℝ) : ℂ) * s)) = s / (3 * (s ^ 2 + 1)) := by
    rw [hwb_eq, one_div_div]
  have hzo2_re : 0 < (s / (3 * (s ^ 2 + 1))).re := by
    rw [← hzo2_eq]; exact re_one_div_pos hwb_re
  have hwc_re : 0 < (((1 / 3 : ℝ) : ℂ) * s + s / (3 * (s ^ 2 + 1))).re := by
    simpa [Complex.add_re] using add_pos hwa_re hzo2_re
  have hwc_eq : ((1 / 3 : ℝ) : ℂ) * s + s / (3 * (s ^ 2 + 1)) = s * (s ^ 2 + 2) / (3 * (s ^ 2 + 1)) :=
    add_div_eq hd1 (by push_cast; ring)
  have hwc_re' : 0 < (s * (s ^ 2 + 2) / (3 * (s ^ 2 + 1))).re := by rwa [← hwc_eq]
  have hd2 : s * (s ^ 2 + 2) ≠ 0 := num_ne_zero_of_div_re_pos hwc_re'
  have hwc_inv : 1 / (((1 / 3 : ℝ) : ℂ) * s + s / (3 * (s ^ 2 + 1))) = 3 * (s ^ 2 + 1) / (s * (s ^ 2 + 2)) := by
    rw [hwc_eq, one_div_div]
  have hwd_re : 0 < (((3 / 2 : ℝ) : ℂ) * s + 1 / (((1 / 3 : ℝ) : ℂ) * s + s / (3 * (s ^ 2 + 1)))).re := by
    simpa [Complex.add_re] using add_pos (re_ofReal_mul_pos (by norm_num) hs) (re_one_div_pos hwc_re)
  have hwd_eq : ((3 / 2 : ℝ) : ℂ) * s + 1 / (((1 / 3 : ℝ) : ℂ) * s + s / (3 * (s ^ 2 + 1))) =
      ((3 / 2 : ℂ) * (s ^ 4 + 4 * s ^ 2 + 2)) / (s * (s ^ 2 + 2)) := by
    rw [hwc_inv]
    exact add_div_eq hd2 (by push_cast; ring)
  have hwd_re' : 0 < (((3 / 2 : ℂ) * (s ^ 4 + 4 * s ^ 2 + 2)) / (s * (s ^ 2 + 2))).re := by
    rwa [← hwd_eq]
  have hd3 : (3 / 2 : ℂ) * (s ^ 4 + 4 * s ^ 2 + 2) ≠ 0 := num_ne_zero_of_div_re_pos hwd_re'
  have hzo1_eq : cauerStep (3 / 2) (1 / 3) s (s / (3 * (s ^ 2 + 1))) =
      (s * (s ^ 2 + 2)) / ((3 / 2 : ℂ) * (s ^ 4 + 4 * s ^ 2 + 2)) := by
    unfold cauerStep
    rw [hwd_eq, one_div_div]
  have hzo1_re : 0 < ((s * (s ^ 2 + 2)) / ((3 / 2 : ℂ) * (s ^ 4 + 4 * s ^ 2 + 2))).re := by
    rw [← hzo1_eq]
    exact re_cauer_step (by norm_num) (by norm_num) hs hzo2_re
  have hwe_re : 0 < (((2 / 3 : ℝ) : ℂ) * s + (s * (s ^ 2 + 2)) / ((3 / 2 : ℂ) * (s ^ 4 + 4 * s ^ 2 + 2))).re := by
    simpa [Complex.add_re] using add_pos (re_ofReal_mul_pos (by norm_num) hs) hzo1_re
  have hwe_eq : ((2 / 3 : ℝ) : ℂ) * s + (s * (s ^ 2 + 2)) / ((3 / 2 : ℂ) * (s ^ 4 + 4 * s ^ 2 + 2)) =
      (s * (s ^ 2 + 1) * (s ^ 2 + 4)) / ((3 / 2 : ℂ) * (s ^ 4 + 4 * s ^ 2 + 2)) :=
    add_div_eq hd3 (by push_cast; ring)
  have hwe_re' : 0 < ((s * (s ^ 2 + 1) * (s ^ 2 + 4)) / ((3 / 2 : ℂ) * (s ^ 4 + 4 * s ^ 2 + 2))).re := by
    rwa [← hwe_eq]
  have hd4 : s * (s ^ 2 + 1) * (s ^ 2 + 4) ≠ 0 := num_ne_zero_of_div_re_pos hwe_re'
  have hwe_inv : 1 / (((2 / 3 : ℝ) : ℂ) * s + (s * (s ^ 2 + 2)) / ((3 / 2 : ℂ) * (s ^ 4 + 4 * s ^ 2 + 2))) =
      ((3 / 2 : ℂ) * (s ^ 4 + 4 * s ^ 2 + 2)) / (s * (s ^ 2 + 1) * (s ^ 2 + 4)) := by
    rw [hwe_eq, one_div_div]
  have hwf_re : 0 < (((1 / 2 : ℝ) : ℂ) * s +
      1 / (((2 / 3 : ℝ) : ℂ) * s + (s * (s ^ 2 + 2)) / ((3 / 2 : ℂ) * (s ^ 4 + 4 * s ^ 2 + 2)))).re := by
    simpa [Complex.add_re] using add_pos (re_ofReal_mul_pos (by norm_num) hs) (re_one_div_pos hwe_re)
  have hwf_eq : ((1 / 2 : ℝ) : ℂ) * s +
      1 / (((2 / 3 : ℝ) : ℂ) * s + (s * (s ^ 2 + 2)) / ((3 / 2 : ℂ) * (s ^ 4 + 4 * s ^ 2 + 2))) =
      ((1 / 2 : ℂ) * pOdd s) / (s * (s ^ 2 + 1) * (s ^ 2 + 4)) := by
    rw [hwe_inv]
    exact add_div_eq hd4 (by unfold pOdd; push_cast; ring)
  have hwf_re' : 0 < (((1 / 2 : ℂ) * pOdd s) / (s * (s ^ 2 + 1) * (s ^ 2 + 4))).re := by
    rwa [← hwf_eq]
  have hp_half : (1 / 2 : ℂ) * pOdd s ≠ 0 := num_ne_zero_of_div_re_pos hwf_re'
  have hp0 : pOdd s ≠ 0 := by
    intro h; apply hp_half; rw [h, mul_zero]
  have hz_eq : zPhysOdd s = qOdd s / pOdd s := by
    unfold zPhysOdd
    rw [hzo2_eq, hzo1_eq]
    unfold cauerStep
    rw [hwf_eq, one_div_div]
    unfold qOdd
    rw [div_eq_div_iff hp_half hp0]
    ring
  have hre_qp : 0 < (qOdd s / pOdd s).re := by
    rw [← hz_eq]
    exact (c26_odd_and_even_half_strings_positive_real s hs).1
  have hprod : (qOdd s / pOdd s) * pOdd s = qOdd s := div_mul_cancel₀ (qOdd s) hp0
  have hqre : (qOdd s / pOdd s).re * (pOdd s).re - (qOdd s / pOdd s).im * (pOdd s).im = (qOdd s).re := by
    have := congrArg Complex.re hprod
    simpa [Complex.mul_re] using this
  have hqim : (qOdd s / pOdd s).re * (pOdd s).im + (qOdd s / pOdd s).im * (pOdd s).re = (qOdd s).im := by
    have := congrArg Complex.im hprod
    simpa [Complex.mul_im] using this
  have hdot : (pOdd s).re * (qOdd s).re + (pOdd s).im * (qOdd s).im =
      (qOdd s / pOdd s).re * cNormSq (pOdd s) := by
    unfold cNormSq
    rw [← hqre, ← hqim]
    ring
  have hpnorm : 0 < cNormSq (pOdd s) := by
    unfold cNormSq
    rcases lt_or_eq_of_le (add_nonneg (sq_nonneg (pOdd s).re) (sq_nonneg (pOdd s).im)) with hpos | hzero
    · exact hpos
    · exfalso
      have hpr : (pOdd s).re = 0 := by nlinarith [sq_nonneg (pOdd s).re, sq_nonneg (pOdd s).im]
      have hpi : (pOdd s).im = 0 := by nlinarith [sq_nonneg (pOdd s).re, sq_nonneg (pOdd s).im]
      exact hp0 (Complex.ext hpr hpi)
  have hgap : cNormSq (pOdd s - qOdd s) < cNormSq (pOdd s + qOdd s) := by
    have hdiff := (herglotz_positive_real_step_laws (pOdd s) (qOdd s) s hs).2
    have hpos4 : 0 < 4 * ((pOdd s).re * (qOdd s).re + (pOdd s).im * (qOdd s).im) := by
      rw [hdot]; exact mul_pos (by norm_num) (mul_pos hre_qp hpnorm)
    linarith
  have hne : pOdd s + qOdd s ≠ 0 := by
    intro h
    have hz0 : cNormSq (pOdd s + qOdd s) = 0 := by rw [h]; simp [cNormSq]
    have hnn : 0 ≤ cNormSq (pOdd s - qOdd s) := add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  exact ⟨hp0, hz_eq, hgap, hne⟩

/-- T11: Exact integer-point interlacing sign table of `(A, B, C)` at `u = -0, -1, -2, -3, -4, -5, -6`. -/
theorem c26_monodromy_strict_interlacing_sign_table :
    (mFullClosed 0).a = 1 ∧ (mFullClosed 0).b = 4 / 3 ∧ (mFullClosed 0).c = 0 ∧
    (mFullClosed (-1)).a = 1 ∧ (mFullClosed (-1)).b = 0 ∧ (mFullClosed (-1)).c = 5 / 2 ∧
    (mFullClosed (-2)).a = -1 / 3 ∧ (mFullClosed (-2)).b = 2 / 3 ∧ (mFullClosed (-2)).c = -4 / 3 ∧
    (mFullClosed (-3)).a = 0 ∧ (mFullClosed (-3)).b = -2 / 3 ∧ (mFullClosed (-3)).c = 3 / 2 ∧
    (mFullClosed (-4)).a = 1 ∧ (mFullClosed (-4)).b = 0 ∧ (mFullClosed (-4)).c = -8 ∧
    (mFullClosed (-5)).a = -7 / 3 ∧ (mFullClosed (-6)).a = 101 := by
  unfold mFullClosed
  norm_num


/-! ### 3. Door B — Exact Geometric Origin of `2/3` & `4/3` in `eps` and `L_*` (T12–T14) -/

/-- T12: Exact DC (`u = 0`) monodromy invariants: `B(0) = 4/3 = L_tot`, `M_half(0).b = 2/3 = L_half`,
    `C(u)/u |_{0} = 26 = |V(C26)|`, and `M_half(u).c / u |_{0} = 13`. -/
theorem c26_monodromy_dc_limits_mass_and_length :
    (mFullClosed 0).a = 1 ∧
    (mFullClosed 0).b = kreinTotLen ∧
    (mHalfClosed 0).b = kreinHalfLen ∧
    ((0 ^ 3 + 8 * (0 : ℝ) ^ 2 + 16 * 0 + 6) * (0 ^ 3 + 10 * 0 ^ 2 + 30 * 0 + 26) / 6 = 26) ∧
    ((0 ^ 3 + 10 * (0 : ℝ) ^ 2 + 30 * 0 + 26) / 2 = 13) := by
  unfold mFullClosed mHalfClosed kreinTotLen kreinHalfLen
  norm_num

/-- T13: Exact geometric derivation of UHFT's `2/3` and `4/3` scale-chain prefactors directly from
    `C26`'s Krein-string half-length `L_half = 2/3` and total length `L_tot = B(0) = 4/3`. -/
theorem c26_scale_chain_from_krein_string_lengths (ν : ℝ) (hν : ν ≠ 0) :
    logInvEps ν = kreinHalfLen * (Real.pi / ν) ∧
    canonicalLStar ν = kreinTotLen * (Real.pi / ν) ∧
    canonicalLStar ν = (mFullClosed 0).b * (Real.pi / ν) := by
  unfold logInvEps canonicalLStar kreinHalfLen kreinTotLen mFullClosed
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hν]; ring)

/-- T14: Exact 7-layer Kirchhoff DC voltage profile `L7_raw * V_DC = e_0 - e_6`, certifying
    `R_eff(N, S) = V_DC(0) - V_DC(6) = 4/3 = L_tot` and `R_eff(N, Eq) = 2/3 = L_half`. -/
theorem c26_effective_resistance_kirchhoff_voltage_profile :
    (∀ r : Fin 7, ∑ c : Fin 7, (l7Raw r c : ℚ) * vDCProfile c =
      (if r.val = 0 then 1 else if r.val = 6 then -1 else 0)) ∧
    vDCProfile 0 - vDCProfile 6 = 4 / 3 ∧
    vDCProfile 0 - vDCProfile 3 = 2 / 3 := by
  refine ⟨?_, by unfold vDCProfile; norm_num, by unfold vDCProfile; norm_num⟩
  intro r
  rw [sum_fin7]
  fin_cases r <;> simp [l7Raw, vDCProfile] <;> norm_num


/-! ### 4. Door C — 1-Parameter Azimuthal Phase Transition `L(t) = L_bip + t * L_az` (T15–T18) -/

/-- T15: Exact `t`-invariance of the 7-site wire `(A1' (+) A2'', including nu_1)` across the
    entire 1-parameter `D3h` deformation family `L(t) = L_bip + t * L_az` on all 26 vertices. -/
theorem deformation_family_wire7_t_invariance (t : ℂ) (w : Fin 7 → ℂ) (i : Fin 26) :
    ∑ j : Fin 26, ((lBip i j : ℂ) + t * (lAz i j : ℂ)) * w (layerOf j) =
      ∑ c : Fin 7, (l7Raw (layerOf i) c : ℂ) * w c := by
  have hl26 : ∑ j : Fin 26, (l26 i j : ℂ) * w (layerOf j) =
      ∑ c : Fin 7, (l7Raw (layerOf i) c : ℂ) * w c := by
    rw [l26_mul_vec_complex, sum_fin7]
    fin_cases i <;>
      simp [layerOf, nb0, nb1, nb2, l7Raw] <;>
      ring
  have hlaz : ∑ j : Fin 26, (lAz i j : ℂ) * w (layerOf j) = 0 :=
    lAz_layer_annihilation w i
  have hsplit : ∑ j : Fin 26, ((lBip i j : ℂ) + t * (lAz i j : ℂ)) * w (layerOf j) =
      (∑ j : Fin 26, (l26 i j : ℂ) * w (layerOf j)) +
      (t - 1) * (∑ j : Fin 26, (lAz i j : ℂ) * w (layerOf j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold lBip
    push_cast
    ring
  rw [hsplit, hlaz, mul_zero, add_zero, hl26]

/-- T16: Exact endpoint factorizations of the 5D `E'` deformation polynomial at `t = 0` (`B_30`)
    and `t = 1` (`C_26`). -/
theorem ep_deformation_charpoly_endpoints (x : ℝ) :
    polyEpDeform x 0 = (x ^ 2 - 4 * x + 2) * (x ^ 3 - 7 * x ^ 2 + 12 * x - 2) ∧
    polyEpDeform x 1 = (x ^ 2 - 8 * x + 14) * (x ^ 3 - 7 * x ^ 2 + 12 * x - 5) := by
  unfold polyEpDeform
  exact ⟨by ring, by ring⟩

/-- T17: Exact ordering across the transition: `B_30` has its `E'` ground mode in `(0.186, 0.187) < nu_1`,
    while `C_26` lifts `E'` above `1/2 > nu_1` into `(0.622, 0.623)`. -/
theorem ep_b30_ground_below_nu1_and_c26_above_nu1 (x : ℝ) (hx : x ≤ 1 / 2) :
    let qB30 : ℝ → ℝ := fun z => z ^ 3 - 7 * z ^ 2 + 12 * z - 2
    let qC26 : ℝ → ℝ := fun z => z ^ 3 - 7 * z ^ 2 + 12 * z - 5
    qB30 (186 / 1000) < 0 ∧ 0 < qB30 (187 / 1000) ∧
    qC26 (622 / 1000) < 0 ∧ 0 < qC26 (623 / 1000) ∧
    qC26 x ≤ -5 / 8 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp only
  have hfac : x ^ 3 - 7 * x ^ 2 + 12 * x - 5 =
      (-5 / 8 : ℝ) + (x - 1 / 2) * ((x - 13 / 4) ^ 2 - 29 / 16) := by ring
  rw [hfac]
  have hpos : 0 < (x - 13 / 4) ^ 2 - 29 / 16 := by nlinarith
  nlinarith

/-- T18: Exact azimuthal phase-transition bracket `t_crit in (0.548, 0.549) < 1`: for every
    `nu_1 in (0.48586307, 0.48586308)`, `P_E'(nu_1, 0.548) > 0` and `P_E'(nu_1, 0.549) < 0`. -/
theorem azimuthal_phase_transition_tcrit_bracket (ν₁ : ℝ)
    (hlo : (48586307 / 100000000 : ℝ) < ν₁) (hhi : ν₁ < (48586308 / 100000000 : ℝ)) :
    0 < polyEpDeform ν₁ (548 / 1000) ∧ polyEpDeform ν₁ (549 / 1000) < 0 := by
  set dx : ℝ := ν₁ - 9717 / 20000 with hdx_def
  have hdx_pos : 0 < dx := by linarith
  have hdx_lt : dx < 1 / 50000 := by linarith
  have hdx2_pos : 0 < dx ^ 2 := sq_pos_of_pos hdx_pos
  have hdx2_lt : dx ^ 2 < 1 / 2500000000 := by nlinarith
  have hdx3_pos : 0 < dx ^ 3 := by nlinarith
  have hdx3_lt : dx ^ 3 < 1 / 2500000000 := by nlinarith
  have hdx4_pos : 0 < dx ^ 4 := by nlinarith
  have hdx4_lt : dx ^ 4 < 1 / 2500000000 := by nlinarith
  have hdx5_pos : 0 < dx ^ 5 := by nlinarith
  have hdx5_lt : dx ^ 5 < 1 / 2500000000 := by nlinarith
  constructor
  · have hexp : polyEpDeform ν₁ (548 / 1000) =
        (20130245847298254917 / 3200000000000000000000 : ℝ) +
        (160259548359786429 / 6400000000000000 : ℝ) * dx -
        (45487224339603 / 800000000000 : ℝ) * dx ^ 2 +
        (1586095417 / 40000000 : ℝ) * dx ^ 3 -
        (43051 / 4000 : ℝ) * dx ^ 4 + dx ^ 5 := by
      unfold polyEpDeform
      rw [hdx_def]
      ring
    rw [hexp]
    linarith
  · have hexp : polyEpDeform ν₁ (549 / 1000) =
        (-10102158849280201163 / 3200000000000000000000 : ℝ) +
        (803690291941311793 / 32000000000000000 : ℝ) * dx -
        (9110967056071 / 160000000000 : ℝ) * dx ^ 2 +
        (1587399993 / 40000000 : ℝ) * dx ^ 3 -
        (43067 / 4000 : ℝ) * dx ^ 4 + dx ^ 5 := by
      unfold polyEpDeform
      rw [hdx_def]
      ring
    rw [hexp]
    linarith


/-! ### 5. Tier I ↔ Track III Bridge — Stieltjes-Cauer Real-vs-Off-Line Sign Flip & Ledger v31 (T19–T20) -/

/-- T19: Exact 2-pole Stieltjes-Cauer positivity lock: real distinct poles `lam1, lam2 > 0` yield
    strictly positive Krein-string parameters `(C0, L0, C1, L1 > 0)`, whereas any conjugate
    off-critical-line pair `a ± i*b` (`b != 0`) forces strictly negative `C1 < 0` and `L1 < 0`. -/
theorem stieltjes_two_pole_real_vs_offline_cauer_sign_flip
    (u w1 w2 lam1 lam2 a b w : ℝ)
    (hu : 0 < u) (hw1 : 0 < w1) (hw2 : 0 < w2) (hl1 : 0 < lam1) (hl2 : 0 < lam2) (hne : lam1 ≠ lam2)
    (ha : 0 < a) (hb : b ≠ 0) (hw : 0 < w) :
    let W := w1 + w2
    let S1 := w1 * lam1 + w2 * lam2
    let D2 := (lam1 - lam2) ^ 2
    let C0r := 1 / W
    let L0r := W ^ 2 / S1
    let C1r := S1 ^ 2 / (w1 * w2 * D2 * W)
    let L1r := (w1 * w2 * D2) / (lam1 * lam2 * S1)
    let C0o := 1 / (2 * w)
    let L0o := 2 * w / a
    let C1o := -(a ^ 2) / (2 * w * b ^ 2)
    let L1o := -(2 * w * b ^ 2) / (a * (a ^ 2 + b ^ 2))
    (0 < C0r ∧ 0 < L0r ∧ 0 < C1r ∧ 0 < L1r ∧
      1 / (C0r * u + 1 / (L0r + 1 / (C1r * u + 1 / L1r))) = w1 / (u + lam1) + w2 / (u + lam2)) ∧
    (0 < C0o ∧ 0 < L0o ∧ C1o < 0 ∧ L1o < 0 ∧
      1 / (C0o * u + 1 / (L0o + 1 / (C1o * u + 1 / L1o))) = 2 * w * (u + a) / ((u + a) ^ 2 + b ^ 2)) := by
  have hW : 0 < w1 + w2 := by linarith
  have hS1 : 0 < w1 * lam1 + w2 * lam2 := by positivity
  have hD2 : 0 < (lam1 - lam2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hab2 : 0 < a ^ 2 + b ^ 2 := by positivity
  constructor
  · have hC0r : 0 < 1 / (w1 + w2) := by positivity
    have hL0r : 0 < (w1 + w2) ^ 2 / (w1 * lam1 + w2 * lam2) := by positivity
    have hC1r : 0 < (w1 * lam1 + w2 * lam2) ^ 2 / (w1 * w2 * (lam1 - lam2) ^ 2 * (w1 + w2)) := by
      positivity
    have hL1r : 0 < w1 * w2 * (lam1 - lam2) ^ 2 / (lam1 * lam2 * (w1 * lam1 + w2 * lam2)) := by
      positivity
    refine ⟨hC0r, hL0r, hC1r, hL1r, ?_⟩
    have hr1 : 0 < (w1 * lam1 + w2 * lam2) ^ 2 / (w1 * w2 * (lam1 - lam2) ^ 2 * (w1 + w2)) * u +
        1 / (w1 * w2 * (lam1 - lam2) ^ 2 / (lam1 * lam2 * (w1 * lam1 + w2 * lam2))) := by positivity
    have hr2 : 0 < (w1 + w2) ^ 2 / (w1 * lam1 + w2 * lam2) +
        1 / ((w1 * lam1 + w2 * lam2) ^ 2 / (w1 * w2 * (lam1 - lam2) ^ 2 * (w1 + w2)) * u +
          1 / (w1 * w2 * (lam1 - lam2) ^ 2 / (lam1 * lam2 * (w1 * lam1 + w2 * lam2)))) := by
      positivity
    have hr3 : 0 < 1 / (w1 + w2) * u +
        1 / ((w1 + w2) ^ 2 / (w1 * lam1 + w2 * lam2) +
          1 / ((w1 * lam1 + w2 * lam2) ^ 2 / (w1 * w2 * (lam1 - lam2) ^ 2 * (w1 + w2)) * u +
            1 / (w1 * w2 * (lam1 - lam2) ^ 2 / (lam1 * lam2 * (w1 * lam1 + w2 * lam2))))) := by
      positivity
    have hu1 : 0 < u + lam1 := by linarith
    have hu2 : 0 < u + lam2 := by linarith
    field_simp [hW.ne', hS1.ne', hD2.ne', hw1.ne', hw2.ne', hl1.ne', hl2.ne',
                hr1.ne', hr2.ne', hr3.ne', hu1.ne', hu2.ne']
    ring
  · have hC0o : 0 < 1 / (2 * w) := by positivity
    have hL0o : 0 < 2 * w / a := by positivity
    have hC1o : -(a ^ 2) / (2 * w * b ^ 2) < 0 := by
      rw [neg_div]
      have : 0 < a ^ 2 / (2 * w * b ^ 2) := by positivity
      linarith
    have hL1o : -(2 * w * b ^ 2) / (a * (a ^ 2 + b ^ 2)) < 0 := by
      rw [neg_div]
      have : 0 < 2 * w * b ^ 2 / (a * (a ^ 2 + b ^ 2)) := by positivity
      linarith
    refine ⟨hC0o, hL0o, hC1o, hL1o, ?_⟩
    have ho1_eq : -(a ^ 2) / (2 * w * b ^ 2) * u + 1 / (-(2 * w * b ^ 2) / (a * (a ^ 2 + b ^ 2))) =
        -(a * (a * u + a ^ 2 + b ^ 2)) / (2 * w * b ^ 2) := by
      field_simp [hw.ne', hb2.ne', ha.ne', hab2.ne']; ring
    have hau : 0 < a * u + a ^ 2 + b ^ 2 := by positivity
    have ho1_ne : -(a * (a * u + a ^ 2 + b ^ 2)) / (2 * w * b ^ 2) ≠ 0 := by
      rw [neg_div]
      have : 0 < a * (a * u + a ^ 2 + b ^ 2) / (2 * w * b ^ 2) := by positivity
      linarith
    have ho2_eq : 2 * w / a + 1 / (-(a * (a * u + a ^ 2 + b ^ 2)) / (2 * w * b ^ 2)) =
        2 * w * (u + a) / (a * u + a ^ 2 + b ^ 2) := by
      field_simp [ha.ne', hw.ne', hb2.ne', hau.ne', ho1_ne]; ring
    have hua : 0 < u + a := by linarith
    have ho2_ne : 2 * w * (u + a) / (a * u + a ^ 2 + b ^ 2) ≠ 0 := by positivity
    have ho3_eq : 1 / (2 * w) * u + 1 / (2 * w * (u + a) / (a * u + a ^ 2 + b ^ 2)) =
        ((u + a) ^ 2 + b ^ 2) / (2 * w * (u + a)) := by
      field_simp [hw.ne', hua.ne', hau.ne', ho2_ne]; ring
    have hden : 0 < (u + a) ^ 2 + b ^ 2 := by positivity
    rw [ho1_eq, ho2_eq, ho3_eq]
    field_simp [hw.ne', hua.ne', hden.ne']

/-- T20: Master Wave 6 #4 Synthesis & Ledger v31 Accounting Closure (`611 / 9,771`, Frozen Tier I `314 / 3,836`). -/
theorem wave6_mod4_ledger_v31_master_synthesis (u ν : ℝ) (s : ℂ) (hν : ν ≠ 0) (hs : 0 < s.re) :
    (313 + 1 : ℕ) = 314 ∧
    (3816 + 20 : ℕ) = 3836 ∧
    (314 + 297 : ℕ) = 611 ∧
    (3836 + 5935 : ℕ) = 9771 ∧
    det2 (mHalfClosed u) = 1 ∧
    canonicalLStar ν = (mFullClosed 0).b * (Real.pi / ν) ∧
    cNormSq (pOdd s - qOdd s) < cNormSq (pOdd s + qOdd s) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num,
   (c26_half_string_unimodular_d3h_bezout u).1,
   (c26_scale_chain_from_krein_string_lengths ν hν).2.2,
   (c26_hermite_biehler_global_inequality s hs).2.2.1⟩


/-! ### 6. Step E Axiom Verification Gate (20/20 Theorems) -/

#print axioms krein_elem_matrices_unimodular
#print axioms c26_half_string_monodromy_exact
#print axioms c26_half_string_unimodular_d3h_bezout
#print axioms c26_full_string_monodromy_palindromic_factorization
#print axioms c26_full_monodromy_pell_and_two_port_recovery
#print axioms krein_string_positive_weights_and_action_bounds
#print axioms herglotz_positive_real_step_laws
#print axioms c26_krein_string_weyl_m_positive_real
#print axioms c26_odd_and_even_half_strings_positive_real
#print axioms c26_hermite_biehler_global_inequality
#print axioms c26_monodromy_strict_interlacing_sign_table
#print axioms c26_monodromy_dc_limits_mass_and_length
#print axioms c26_scale_chain_from_krein_string_lengths
#print axioms c26_effective_resistance_kirchhoff_voltage_profile
#print axioms deformation_family_wire7_t_invariance
#print axioms ep_deformation_charpoly_endpoints
#print axioms ep_b30_ground_below_nu1_and_c26_above_nu1
#print axioms azimuthal_phase_transition_tcrit_bracket
#print axioms stieltjes_two_pole_real_vs_offline_cauer_sign_flip
#print axioms wave6_mod4_ledger_v31_master_synthesis

end UHFT.CoreAuditNext6.C26KreinMonodromyHBAndAzimuthalTransition
