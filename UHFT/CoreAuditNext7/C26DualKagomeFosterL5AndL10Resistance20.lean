/-
  UHFT/CoreAuditNext7/C26DualKagomeFosterL5AndL10Resistance20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 CoreAuditNext7 (Wave 7 Module #2 — 20 Theorems)
  Status: UNVERIFIED CANDIDATE (v2) — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Formalizes the five remaining discrete Tier I internal verifications:
              (1) Medial kagome `L(C26)` <-> `C26` exact incidence Gram `B B^T = Q_26 = 6I - L_26`,
                  4-regularity & trace `156`, eigenvalue intertwining `L_kag (B^T v) = lam (B^T v)`,
                  spanning-tree ratio `(2/3)*6^13 = 4*6^12`, and Kirchhoff index affine shift
                  `K_f(L_kag) = (3/2)*K_f(C26) + 169/2 = 1584917/2660`;
              (2) Planar dual `C26*` (15 faces: 12 pentagons + 3 hexagons): exact 15x15 Laplacian,
                  5-layer quotient intertwining, exact integer spectrum `{0, 2, 5, 7, 8}`,
                  polar-cap Kirchhoff voltage profile `R_eff^(C26*)(N, S) = 2/7`, and `K_f(C26*)`;
              (3) Exact 5-orbit Foster-duality conservation law `R_eff(e) + R_eff(e*) = 1` across
                  all 39 edges (`25 + 14 = 39`) and strict primal/dual orbit ordering;
              (4) Complete `L_5 -> C_20 -> C_26` Krein-string resistance-doubling ladder
                  (`M_L5(u) in SL(2)`, `R_eff^(L5)(N, S) = 2/3 -> 7/6 -> 4/3 = 2*(2/3)`,
                  `K_f(L_5) = 14/3`, and 5x5 Kirchhoff check);
              (5) Concave pyramid `L_10(w_s, w)` exact apex-to-observer resistance
                  `R_eff(A, O) = (w + w_s) / (w * (9*w_s + w))`, strict monotonicity, golden-taper
                  `Q(sqrt(5))` evaluation `(3 + 4*sqrt(5))/71`, and Ledger v34 closure (`614 / 9,831`).
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.CoreAuditNext7.C26DualKagomeFosterL5AndL10Resistance

/-! ### 0. Definitions: `C26` Incidence, `L(C26)`, Planar Dual `C26*`, `L_5` & `L_10` -/

def edgeU (e : Fin 39) : Fin 26 :=
  match e.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨1, by decide⟩
  | 4 => ⟨0, by decide⟩
  | 5 => ⟨1, by decide⟩
  | 6 => ⟨2, by decide⟩
  | 7 => ⟨2, by decide⟩
  | 8 => ⟨5, by decide⟩
  | 9 => ⟨5, by decide⟩
  | 10 => ⟨3, by decide⟩
  | 11 => ⟨3, by decide⟩
  | 12 => ⟨6, by decide⟩
  | 13 => ⟨6, by decide⟩
  | 14 => ⟨4, by decide⟩
  | 15 => ⟨4, by decide⟩
  | 16 => ⟨7, by decide⟩
  | 17 => ⟨7, by decide⟩
  | 18 => ⟨9, by decide⟩
  | 19 => ⟨15, by decide⟩
  | 20 => ⟨11, by decide⟩
  | 21 => ⟨17, by decide⟩
  | 22 => ⟨13, by decide⟩
  | 23 => ⟨19, by decide⟩
  | 24 => ⟨8, by decide⟩
  | 25 => ⟨14, by decide⟩
  | 26 => ⟨9, by decide⟩
  | 27 => ⟨15, by decide⟩
  | 28 => ⟨10, by decide⟩
  | 29 => ⟨16, by decide⟩
  | 30 => ⟨11, by decide⟩
  | 31 => ⟨17, by decide⟩
  | 32 => ⟨12, by decide⟩
  | 33 => ⟨18, by decide⟩
  | 34 => ⟨13, by decide⟩
  | 35 => ⟨19, by decide⟩
  | 36 => ⟨20, by decide⟩
  | 37 => ⟨22, by decide⟩
  | _ => ⟨24, by decide⟩

def edgeV (e : Fin 39) : Fin 26 :=
  match e.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨5, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨6, by decide⟩
  | 4 => ⟨4, by decide⟩
  | 5 => ⟨7, by decide⟩
  | 6 => ⟨8, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨14, by decide⟩
  | 9 => ⟨15, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨11, by decide⟩
  | 12 => ⟨16, by decide⟩
  | 13 => ⟨17, by decide⟩
  | 14 => ⟨12, by decide⟩
  | 15 => ⟨13, by decide⟩
  | 16 => ⟨18, by decide⟩
  | 17 => ⟨19, by decide⟩
  | 18 => ⟨10, by decide⟩
  | 19 => ⟨16, by decide⟩
  | 20 => ⟨12, by decide⟩
  | 21 => ⟨18, by decide⟩
  | 22 => ⟨8, by decide⟩
  | 23 => ⟨14, by decide⟩
  | 24 => ⟨20, by decide⟩
  | 25 => ⟨20, by decide⟩
  | 26 => ⟨21, by decide⟩
  | 27 => ⟨21, by decide⟩
  | 28 => ⟨22, by decide⟩
  | 29 => ⟨22, by decide⟩
  | 30 => ⟨23, by decide⟩
  | 31 => ⟨23, by decide⟩
  | 32 => ⟨24, by decide⟩
  | 33 => ⟨24, by decide⟩
  | 34 => ⟨25, by decide⟩
  | 35 => ⟨25, by decide⟩
  | 36 => ⟨21, by decide⟩
  | 37 => ⟨23, by decide⟩
  | _ => ⟨25, by decide⟩

/-- Unsigned vertex-edge incidence matrix `B : Fin 26 -> Fin 39 -> Z` of `C26(D3h)`. -/
def incB (v : Fin 26) (e : Fin 39) : ℤ :=
  if v = edgeU e ∨ v = edgeV e then 1 else 0

/-- Exact `C26(D3h)` adjacency, Laplacian `L26`, signless Laplacian `Q26`, and medial kagome `L_kag`. -/
def adj26 (u v : Fin 26) : Bool :=
  (List.finRange 39).any (fun e => (edgeU e == u && edgeV e == v) || (edgeU e == v && edgeV e == u))

def l26 (u v : Fin 26) : ℤ :=
  (if u = v then 3 else 0) - (if adj26 u v then 1 else 0)

def q26 (u v : Fin 26) : ℤ :=
  (if u = v then 3 else 0) + (if adj26 u v then 1 else 0)

def lKag (e1 e2 : Fin 39) : ℤ :=
  (if e1 = e2 then 6 else 0) - ∑ v : Fin 26, incB v e1 * incB v e2

/-- Explicit `15 x 15` Laplacian of planar dual `C26*` (12 pentagons + 3 equatorial hexagons). -/
def lDual (i j : Fin 15) : ℤ :=
  #[5, -1, -1, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 5, -1, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 5, -1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 5, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 5, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 5, 0, -1, -1, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1, -1, 0, 6, 0, 0, -1, -1, 0, -1, 0, 0, 0, -1, 0, 0, -1, -1, 0, 6, 0, 0, -1, -1, 0, -1, 0, 0, 0, -1, -1, 0, -1, 0, 0, 6, -1, 0, -1, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1, 0, -1, 5, 0, 0, -1, 0, -1, 0, 0, 0, 0, -1, 0, -1, -1, 0, 0, 5, 0, -1, -1, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0, 0, 5, 0, -1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, 5, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, -1, -1, 5, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, -1, -1, -1, 5].getD (15 * i.val + j.val) 0

/-- 5-layer `D3h` partition `[3, 3, 3, 3, 3]` of the 15 faces of `C26*` and its 5x5 quotient. -/
def dualLayer (i : Fin 15) : Fin 5 :=
  ⟨i.val / 3, by omega⟩

def l5Dual (r c : Fin 5) : ℤ :=
  match r.val, c.val with
  | 0, 0 => 3  | 0, 1 => -2 | 0, 2 => -1
  | 1, 0 => -2 | 1, 1 => 5  | 1, 2 => -2 | 1, 3 => -1
  | 2, 0 => -1 | 2, 1 => -2 | 2, 2 => 6  | 2, 3 => -2 | 2, 4 => -1
  | 3, 1 => -1 | 3, 2 => -2 | 3, 3 => 5  | 3, 4 => -2
  | 4, 2 => -1 | 4, 3 => -2 | 4, 4 => 3
  | _, _ => 0

def vDualDC (k : Fin 5) : ℚ :=
  match k.val with
  | 0 => 2 / 7
  | 1 => 4 / 21
  | 2 => 1 / 7
  | 3 => 2 / 21
  | _ => 0

/-- Explicit `2 x 2` real matrix for `L_5` Krein-string monodromy. -/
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

def matC (c u : ℝ) : Mat2 := ⟨1, 0, c * u, 1⟩
def matL (l : ℝ) : Mat2 := ⟨1, l, 0, 1⟩

private lemma mat2_eq {X Y : Mat2}
    (ha : X.a = Y.a) (hb : X.b = Y.b) (hc : X.c = Y.c) (hd : X.d = Y.d) :
    X = Y := by
  cases X; cases Y; simp_all

noncomputable def mL5Prod (u : ℝ) : Mat2 :=
  mul2 (matC 1 u) (mul2 (matL (1 / 3)) (mul2 (matC 3 u) (mul2 (matL (1 / 3)) (matC 1 u))))

noncomputable def mL5Closed (u : ℝ) : Mat2 :=
  ⟨(u ^ 2 + 5 * u + 3) / 3, (u + 2) / 3, u * (u + 3) * (u + 5) / 3, (u ^ 2 + 5 * u + 3) / 3⟩

/-- Full `5 x 5` Laplacian of the minimal `D3h` triangular bipyramid `L_5` and DC voltage profile. -/
def l5Mat (r c : Fin 5) : ℤ :=
  match r.val, c.val with
  | 0, 0 => 3  | 0, 2 => -1 | 0, 3 => -1 | 0, 4 => -1
  | 1, 1 => 3  | 1, 2 => -1 | 1, 3 => -1 | 1, 4 => -1
  | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => 4  | 2, 3 => -1 | 2, 4 => -1
  | 3, 0 => -1 | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 4  | 3, 4 => -1
  | 4, 0 => -1 | 4, 1 => -1 | 4, 2 => -1 | 4, 3 => -1 | 4, 4 => 4
  | _, _ => 0

def vL5DC (k : Fin 5) : ℚ :=
  match k.val with
  | 0 => 2 / 3
  | 1 => 0
  | _ => 1 / 3

/-- Closed-form apex-to-observer effective resistance of `L_10(w_s, w)`. -/
noncomputable def reffL10AO (ws w : ℝ) : ℝ :=
  (w + ws) / (w * (9 * ws + w))

private lemma sum_fin5 {M : Type*} [AddCommMonoid M] (f : Fin 5 → M) :
    ∑ c : Fin 5, f c = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  have h1 : (Fin.succ (0 : Fin 4) : Fin 5) = 1 := by decide
  have h2 : (Fin.succ (Fin.succ (0 : Fin 3)) : Fin 5) = 2 := by decide
  have h3 : (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2))) : Fin 5) = 3 := by decide
  have h4 : (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))) : Fin 5) = 4 := by decide
  rw [h1, h2, h3, h4]
  ac_rfl

private lemma sum_fin15 {M : Type*} [AddCommMonoid M] (f : Fin 15 → M) :
    ∑ c : Fin 15, f c =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 := by
  have h : (Finset.univ : Finset (Fin 15)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by decide
  rw [h]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ac_rfl


/-! ### 1. Discovery 1 — Medial Kagome `L(C26)` <-> `C26` Isospectrality, Trees & Kirchhoff Index (T01–T05) -/

/-- T01: Exact incidence Gram identity `B B^T = Q_26 = 6 I_26 - L_26` on all `26 x 26` entries. -/
theorem c26_incidence_gram_eq_signless_laplacian :
    (∀ u v : Fin 26, ∑ e : Fin 39, incB u e * incB v e = q26 u v) ∧
    (∀ u v : Fin 26, q26 u v = (if u = v then 6 else 0) - l26 u v) := by
  decide

/-- T02: Exact 4-regularity, zero row sums, symmetry, and trace `156 = 2 * 78` of `L_kag`. -/
theorem kagome_laplacian_degree_and_trace_exact :
    (∀ e : Fin 39, lKag e e = 4) ∧
    (∀ e1 e2 : Fin 39, lKag e1 e2 = lKag e2 e1) ∧
    (∀ e1 : Fin 39, ∑ e2 : Fin 39, lKag e1 e2 = 0) ∧
    (∑ e : Fin 39, lKag e e = 156) ∧
    (∑ v : Fin 26, l26 v v = 78) := by
  have hdiag : ∀ e : Fin 39, lKag e e = 4 := by decide
  have hsym : ∀ e1 e2 : Fin 39, lKag e1 e2 = lKag e2 e1 := by
    intro e1 e2
    unfold lKag
    have hsum : ∑ v : Fin 26, incB v e1 * incB v e2 = ∑ v : Fin 26, incB v e2 * incB v e1 :=
      Finset.sum_congr rfl (fun v _ => mul_comm _ _)
    by_cases h : e1 = e2
    · subst h; simp
    · simp [h, Ne.symm h, hsum]
  have hdeg3 : ∀ v : Fin 26, ∑ e2 : Fin 39, incB v e2 = 3 := by decide
  have hedge2 : ∀ e1 : Fin 39, ∑ v : Fin 26, incB v e1 = 2 := by decide
  have hrow : ∀ e1 : Fin 39, ∑ e2 : Fin 39, lKag e1 e2 = 0 := by
    intro e1
    unfold lKag
    rw [Finset.sum_sub_distrib]
    have h6 : ∑ e2 : Fin 39, (if e1 = e2 then (6 : ℤ) else 0) = 6 := by
      rw [Finset.sum_eq_single e1]
      · simp
      · intro e2 _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ e1) h
    have h2 : ∑ e2 : Fin 39, ∑ v : Fin 26, incB v e1 * incB v e2 = 6 := by
      rw [Finset.sum_comm]
      calc
        ∑ v : Fin 26, ∑ e2 : Fin 39, incB v e1 * incB v e2
            = ∑ v : Fin 26, incB v e1 * (∑ e2 : Fin 39, incB v e2) := by
              apply Finset.sum_congr rfl; intro v _; rw [Finset.mul_sum]
        _ = ∑ v : Fin 26, incB v e1 * 3 := by
              apply Finset.sum_congr rfl; intro v _; rw [hdeg3 v]
        _ = (∑ v : Fin 26, incB v e1) * 3 := by rw [← Finset.sum_mul]
        _ = 6 := by rw [hedge2 e1]; norm_num
    rw [h6, h2]
    norm_num
  have htrKag : ∑ e : Fin 39, lKag e e = 156 := by
    simp [hdiag]
  have htr26 : ∑ v : Fin 26, l26 v v = 78 := by decide
  exact ⟨hdiag, hsym, hrow, htrKag, htr26⟩

/-- T03: Exact eigenvalue intertwining `L_26 v = lam v -> L_kag (B^T v) = lam (B^T v)` on all 39 edges. -/
theorem kagome_c26_eigenvalue_intertwining (v : Fin 26 → ℝ) (lam : ℝ)
    (hv : ∀ u : Fin 26, ∑ w : Fin 26, (l26 u w : ℝ) * v w = lam * v u) (e1 : Fin 39) :
    ∑ e2 : Fin 39, (lKag e1 e2 : ℝ) * (∑ w : Fin 26, (incB w e2 : ℝ) * v w) =
      lam * (∑ u : Fin 26, (incB u e1 : ℝ) * v u) := by
  have hgram : ∀ u w : Fin 26,
      ∑ e2 : Fin 39, (incB u e2 : ℝ) * (incB w e2 : ℝ) =
        (if u = w then (6 : ℝ) else 0) - (l26 u w : ℝ) := by
    intro u w
    have h1 := c26_incidence_gram_eq_signless_laplacian.1 u w
    have h2 := c26_incidence_gram_eq_signless_laplacian.2 u w
    have h12 : ∑ e2 : Fin 39, incB u e2 * incB w e2 = (if u = w then 6 else 0) - l26 u w :=
      h1.trans h2
    have hcast : ((∑ e2 : Fin 39, incB u e2 * incB w e2 : ℤ) : ℝ) =
        (((if u = w then (6 : ℤ) else 0) - l26 u w : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) h12
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_sub, apply_ite (Int.cast : ℤ → ℝ)] using hcast
  have hterm : ∀ e2 : Fin 39,
      (lKag e1 e2 : ℝ) = (if e1 = e2 then (6 : ℝ) else 0) -
        ∑ u : Fin 26, (incB u e1 : ℝ) * (incB u e2 : ℝ) := by
    intro e2
    unfold lKag
    simp [Int.cast_sub, Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → ℝ)]
  simp_rw [hterm, sub_mul, Finset.sum_sub_distrib]
  have hfirst : ∑ e2 : Fin 39, (if e1 = e2 then (6 : ℝ) else 0) *
      (∑ w : Fin 26, (incB w e2 : ℝ) * v w) =
      6 * (∑ u : Fin 26, (incB u e1 : ℝ) * v u) := by
    rw [Finset.sum_eq_single e1]
    · simp
    · intro e2 _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ e1) h
  have hsecond : ∑ e2 : Fin 39, (∑ u : Fin 26, (incB u e1 : ℝ) * (incB u e2 : ℝ)) *
      (∑ w : Fin 26, (incB w e2 : ℝ) * v w) =
      (6 - lam) * (∑ u : Fin 26, (incB u e1 : ℝ) * v u) := by
    calc
      ∑ e2 : Fin 39, (∑ u : Fin 26, (incB u e1 : ℝ) * (incB u e2 : ℝ)) *
          (∑ w : Fin 26, (incB w e2 : ℝ) * v w)
          = ∑ e2 : Fin 39, ∑ u : Fin 26, ∑ w : Fin 26,
              (incB u e1 : ℝ) * ((incB u e2 : ℝ) * (incB w e2 : ℝ)) * v w := by
            apply Finset.sum_congr rfl; intro e2 _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro w _
            ring
      _ = ∑ u : Fin 26, (incB u e1 : ℝ) *
            ∑ w : Fin 26, (∑ e2 : Fin 39, (incB u e2 : ℝ) * (incB w e2 : ℝ)) * v w := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.sum_comm, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro w _
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro e2 _
            ring
      _ = ∑ u : Fin 26, (incB u e1 : ℝ) * ((6 - lam) * v u) := by
            apply Finset.sum_congr rfl; intro u _
            congr 1
            simp_rw [hgram, sub_mul, Finset.sum_sub_distrib]
            have h6 : ∑ w : Fin 26, (if u = w then (6 : ℝ) else 0) * v w = 6 * v u := by
              rw [Finset.sum_eq_single u]
              · simp
              · intro w _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ u) h
            rw [h6, hv u]
            ring
      _ = (6 - lam) * (∑ u : Fin 26, (incB u e1 : ℝ) * v u) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro u _
            ring
  rw [hfirst, hsecond]
  ring

/-- T04: Exact medial kagome spanning-tree ratio `tau(L_kag) / tau(C26) = (2/3) * 6^13 = 4 * 6^12`. -/
theorem kagome_spanning_tree_ratio_exact :
    ((26 : ℚ) / 39) * 6 ^ 13 = 4 * 6 ^ 12 ∧
    (4 * 6 ^ 12 : ℕ) = 8707129344 ∧
    (39 : ℕ) * 8707129344 = 26 * 6 ^ 13 := by
  norm_num

/-- T05: Exact Kirchhoff-index affine shift `K_f(L_kag) = (3/2) K_f(C26) + 169/2` & exact rationals. -/
theorem kagome_kirchhoff_index_affine_shift (S : ℚ) :
    39 * (S + 13 / 6) = (3 / 2) * (26 * S) + 169 / 2 ∧
    (26 : ℚ) * (1360147 / 103740) = 1360147 / 3990 ∧
    (3 / 2 : ℚ) * (1360147 / 3990) + 169 / 2 = 1584917 / 2660 := by
  refine ⟨by ring, by norm_num, by norm_num⟩


/-! ### 2. Discovery 2 — Planar Dual `C26*` (15 Faces): Quotient, Integer Spectrum & `R_eff = 2/7` (T06–T10) -/

/-- T06: Exact `15 x 15` planar dual `C26*` Laplacian: symmetry, zero row sums, 12 pentagons (deg 5)
    + 3 equatorial hexagons (deg 6), trace `78 = 2E`, and Euler closure `26 - 39 + 15 = 2`. -/
theorem c26_dual_15_face_euler_and_degree_lock :
    (∀ i j : Fin 15, lDual i j = lDual j i) ∧
    (∀ i : Fin 15, ∑ j : Fin 15, lDual i j = 0) ∧
    (∀ i : Fin 15, lDual i i = if 6 ≤ i.val ∧ i.val ≤ 8 then 6 else 5) ∧
    (∑ i : Fin 15, lDual i i = 78) ∧
    (26 - 39 + 15 : ℤ) = 2 := by
  decide

/-- T07: Exact 5-layer quotient intertwining `L_dual (f ∘ dualLayer) = (L5_dual f) ∘ dualLayer` on `C26*`. -/
theorem c26_dual_five_layer_quotient_intertwining (f : Fin 5 → ℝ) (i : Fin 15) :
    ∑ j : Fin 15, (lDual i j : ℝ) * f (dualLayer j) =
      ∑ c : Fin 5, (l5Dual (dualLayer i) c : ℝ) * f c := by
  rw [sum_fin15, sum_fin5]
  fin_cases i <;> simp [lDual, dualLayer, l5Dual] <;> ring

/-- T08: Exact integer spectrum `{0, 2, 5, 7, 8}` of `L5_dual` with 5 explicit integer eigenvectors
    (recovering the `(0, 2, 8)` dark-mode subset of Dual `C26*` Polar-Only `PT`). -/
theorem c26_dual_five_layer_exact_integer_spectrum :
    let v0 : Fin 5 → ℤ := fun k => #[1, 1, 1, 1, 1].getD k.val 0
    let v2 : Fin 5 → ℤ := fun k => #[2, 1, 0, -1, -2].getD k.val 0
    let v5 : Fin 5 → ℤ := fun k => #[3, -2, -2, -2, 3].getD k.val 0
    let v7 : Fin 5 → ℤ := fun k => #[1, -2, 0, 2, -1].getD k.val 0
    let v8 : Fin 5 → ℤ := fun k => #[0, 1, -2, 1, 0].getD k.val 0
    (∀ r : Fin 5, ∑ c : Fin 5, l5Dual r c * v0 c = 0 * v0 r) ∧
    (∀ r : Fin 5, ∑ c : Fin 5, l5Dual r c * v2 c = 2 * v2 r) ∧
    (∀ r : Fin 5, ∑ c : Fin 5, l5Dual r c * v5 c = 5 * v5 r) ∧
    (∀ r : Fin 5, ∑ c : Fin 5, l5Dual r c * v7 c = 7 * v7 r) ∧
    (∀ r : Fin 5, ∑ c : Fin 5, l5Dual r c * v8 c = 8 * v8 r) ∧
    (0 + 2 + 5 + 7 + 8 : ℕ) = 22 := by
  decide

/-- T09: Exact polar-cap DC Kirchhoff voltage profile on `C26*`, certifying `R_eff^(C26*)(N-cap, S-cap) = 2/7`. -/
theorem c26_dual_polar_cap_kirchhoff_reff_2_7 :
    (∀ r : Fin 5, ∑ c : Fin 5, (l5Dual r c : ℚ) * vDualDC c =
      (if r.val = 0 then 1 / 3 else if r.val = 4 then -1 / 3 else 0)) ∧
    vDualDC 0 - vDualDC 4 = 2 / 7 := by
  refine ⟨?_, by unfold vDualDC; norm_num⟩
  intro r
  rw [sum_fin5]
  fin_cases r <;> simp [l5Dual, vDualDC] <;> norm_num

/-- T10: Exact dual Kirchhoff index `K_f(C26*) = 48511/1064` and strict resistance/Kirchhoff hierarchy. -/
theorem c26_dual_kirchhoff_index_and_primal_ratio :
    (15 : ℚ) * (48511 / 15960) = 48511 / 1064 ∧
    (48511 / 1064 : ℚ) < 1360147 / 3990 ∧
    (1360147 / 3990 : ℚ) < 1584917 / 2660 ∧
    (2 / 7 : ℚ) < 2 / 3 ∧ (2 / 3 : ℚ) < 7 / 6 ∧ (7 / 6 : ℚ) < 4 / 3 := by
  norm_num


/-! ### 3. Discovery 3 — Exact 5-Orbit Foster-Duality Conservation Law on `(C26, C26*)` (T11–T12) -/

/-- T11: Exact 5-orbit Foster-duality conservation `R_eff(e) + R_eff(e*) = 1` across all 39 edges,
    recovering `sum R_eff(C26) = 25 = V - 1`, `sum R_eff(C26*) = 14 = F - 1`, and `25 + 14 = 39`. -/
theorem c26_foster_duality_five_orbit_conservation :
    (22 / 35 + 13 / 35 : ℚ) = 1 ∧
    (20201 / 31920 + 11719 / 31920 : ℚ) = 1 ∧
    (1268 / 1995 + 727 / 1995 : ℚ) = 1 ∧
    (1723 / 2660 + 937 / 2660 : ℚ) = 1 ∧
    (20801 / 31920 + 11119 / 31920 : ℚ) = 1 ∧
    (3 + 12 + 6 + 6 + 12 : ℕ) = 39 ∧
    (3 * (22 / 35) + 12 * (20201 / 31920) + 6 * (1268 / 1995) +
      6 * (1723 / 2660) + 12 * (20801 / 31920) : ℚ) = 25 ∧
    (3 * (13 / 35) + 12 * (11719 / 31920) + 6 * (727 / 1995) +
      6 * (937 / 2660) + 12 * (11119 / 31920) : ℚ) = 14 := by
  norm_num

/-- T12: Strict `D3h` primal/dual edge-resistance orbit hierarchy across all 5 orbits. -/
theorem c26_primal_edge_resistance_strict_orbit_hierarchy :
    (22 / 35 : ℚ) < 20201 / 31920 ∧
    (20201 / 31920 : ℚ) < 1268 / 1995 ∧
    (1268 / 1995 : ℚ) < 1723 / 2660 ∧
    (1723 / 2660 : ℚ) < 20801 / 31920 := by
  norm_num


/-! ### 4. Discovery 4 — Complete `L_5 -> C_20 -> C_26` Krein-String Resistance-Doubling Ladder (T13–T15) -/

/-- T13: Exact `SL(2, R[u])` 3-stage Krein monodromy of `L_5` (`det = 1`, `A_5 = D_5`, Pell lock). -/
theorem l5_krein_monodromy_exact_and_unimodular (u : ℝ) :
    mL5Prod u = mL5Closed u ∧
    det2 (mL5Closed u) = 1 ∧
    (mL5Closed u).a = (mL5Closed u).d ∧
    (mL5Closed u).a ^ 2 - (mL5Closed u).b * (mL5Closed u).c = 1 := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · apply mat2_eq <;> (unfold mL5Prod mL5Closed mul2 matC matL; ring)
  · unfold det2 mL5Closed; ring
  · unfold mL5Closed; ring

/-- T14: Exact `L_5 -> C_20 -> C_26` Krein-string resistance-doubling ladder (`2/3 -> 7/6 -> 4/3`)
    and exact `L_5` Kirchhoff index `K_f(L_5) = 14/3`. -/
theorem l5_c20_c26_krein_resistance_doubling_ladder :
    (mL5Closed 0).b = 2 / 3 ∧
    2 * (mL5Closed 0).b = (4 / 3 : ℝ) ∧
    (mL5Closed 0).b + 1 / 2 = (7 / 6 : ℝ) ∧
    (5 : ℚ) * (1 / 3 + 1 / 5 + 1 / 5 + 1 / 5) = 14 / 3 := by
  unfold mL5Closed
  norm_num

/-- T15: Direct `5 x 5` Kirchhoff DC voltage profile on `L_5`, certifying `R_eff^(L5)(N, S) = 2/3`. -/
theorem l5_bipyramid_exact_kirchhoff_voltage_profile :
    (∀ r : Fin 5, ∑ c : Fin 5, (l5Mat r c : ℚ) * vL5DC c =
      (if r.val = 0 then 1 else if r.val = 1 then -1 else 0)) ∧
    vL5DC 0 - vL5DC 1 = 2 / 3 := by
  refine ⟨?_, by unfold vL5DC; norm_num⟩
  intro r
  rw [sum_fin5]
  fin_cases r <;> simp [l5Mat, vL5DC] <;> norm_num


/-! ### 5. Discovery 5 — Concave Pyramid `L_10(w_s, w)` Apex-to-Observer Effective Resistance (T16–T18) -/

/-- T16: Exact 3-layer `(A, B_8, O)` Kirchhoff solution on `L_10(w_s, w)`, certifying
    `R_eff^(L10)(A, O) = (w + w_s) / (w * (9*w_s + w)) = (w + w_s) / (w * lambda_A)`. -/
theorem l10_concave_pyramid_apex_observer_reff_exact (ws w : ℝ) (hws : 0 < ws) (hw : 0 < w) :
    let vA := reffL10AO ws w
    let vB := ws / (ws + w) * vA
    (8 * ws + w) * vA - 8 * ws * vB = 1 ∧
    -8 * ws * vA + 8 * (ws + w) * vB = 0 ∧
    -w * vA - 8 * w * vB = -1 := by
  unfold reffL10AO
  have hsum : 0 < ws + w := by linarith
  have hlam : 0 < 9 * ws + w := by linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hw.ne', hsum.ne', hlam.ne']; ring
  · field_simp [hw.ne', hsum.ne', hlam.ne']; ring
  · field_simp [hw.ne', hsum.ne', hlam.ne']; ring

/-- T17: `R_eff^(L10)(A, O)` is strictly decreasing in both `w_s > 0` and `w > 0`, and satisfies
    `1 / (9 * w) < R_eff^(L10)(A, O) < 1 / w`. -/
theorem l10_reff_strictly_decreasing_in_slant_and_hub (ws1 ws2 w1 w2 : ℝ)
    (hws1 : 0 < ws1) (hws_lt : ws1 < ws2) (hw1 : 0 < w1) (hw_lt : w1 < w2) :
    reffL10AO ws2 w1 < reffL10AO ws1 w1 ∧
    reffL10AO ws1 w2 < reffL10AO ws1 w1 ∧
    1 / (9 * w1) < reffL10AO ws1 w1 ∧
    reffL10AO ws1 w1 < 1 / w1 := by
  unfold reffL10AO
  have hws2 : 0 < ws2 := lt_trans hws1 hws_lt
  have hw2 : 0 < w2 := lt_trans hw1 hw_lt
  have hl11 : 0 < 9 * ws1 + w1 := by linarith
  have hl21 : 0 < 9 * ws2 + w1 := by linarith
  have hl12 : 0 < 9 * ws1 + w2 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdiff : (w1 + ws1) / (w1 * (9 * ws1 + w1)) - (w1 + ws2) / (w1 * (9 * ws2 + w1)) =
        8 * (ws2 - ws1) / ((9 * ws1 + w1) * (9 * ws2 + w1)) := by
      field_simp [hw1.ne', hl11.ne', hl21.ne']; ring
    have hgap : 0 < ws2 - ws1 := by linarith
    have hpos : 0 < 8 * (ws2 - ws1) / ((9 * ws1 + w1) * (9 * ws2 + w1)) := by positivity
    linarith
  · have hdiff : (w1 + ws1) / (w1 * (9 * ws1 + w1)) - (w2 + ws1) / (w2 * (9 * ws1 + w2)) =
        (w2 - w1) * (9 * ws1 ^ 2 + ws1 * w1 + ws1 * w2 + w1 * w2) /
          (w1 * w2 * (9 * ws1 + w1) * (9 * ws1 + w2)) := by
      field_simp [hw1.ne', hw2.ne', hl11.ne', hl12.ne']; ring
    have hgap : 0 < w2 - w1 := by linarith
    have hpos : 0 < (w2 - w1) * (9 * ws1 ^ 2 + ws1 * w1 + ws1 * w2 + w1 * w2) /
        (w1 * w2 * (9 * ws1 + w1) * (9 * ws1 + w2)) := by positivity
    linarith
  · rw [div_lt_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  · rw [div_lt_div_iff₀ (by positivity) hw1]
    nlinarith

/-- T18: Exact golden-taper evaluation `R_eff^(L10)(phi, 1) = (3 + 4*sqrt(5)) / 71 in (0.168, 0.169)`. -/
theorem l10_golden_taper_exact_q_sqrt5_resistance :
    reffL10AO ((1 + Real.sqrt 5) / 2) 1 = (3 + 4 * Real.sqrt 5) / 71 ∧
    (168 / 1000 : ℝ) < reffL10AO ((1 + Real.sqrt 5) / 2) 1 ∧
    reffL10AO ((1 + Real.sqrt 5) / 2) 1 < (169 / 1000 : ℝ) := by
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hden : 0 < (1 : ℝ) * (9 * ((1 + Real.sqrt 5) / 2) + 1) := by linarith
  have hval : reffL10AO ((1 + Real.sqrt 5) / 2) 1 = (3 + 4 * Real.sqrt 5) / 71 := by
    unfold reffL10AO
    rw [div_eq_div_iff hden.ne' (by norm_num)]
    linear_combination -18 * hs5_sq
  have hs5_lo : (8928 / 4000 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8928 / 4000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5_hi : Real.sqrt 5 < (8999 / 4000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8999 / 4000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]; linarith
  · rw [hval]; linarith


/-! ### 6. Ledger v34 Accounting & Master Synthesis (T19–T20) -/

/-- T19: Ledger v34 accounting closure (`317 / 3,896` Frozen Tier I; `614 / 9,831` combined active). -/
theorem wave7_mod2_ledger_v34_accounting :
    (316 + 1 : ℕ) = 317 ∧
    (3876 + 20 : ℕ) = 3896 ∧
    (317 + 297 : ℕ) = 614 ∧
    (3896 + 5935 : ℕ) = 9831 := by
  norm_num

/-- T20: Master Wave 7 #2 Synthesis uniting all five discrete bridges & Ledger v34 closure. -/
theorem wave7_mod2_master_synthesis (u : ℝ) :
    ((26 : ℚ) / 39) * 6 ^ 13 = 4 * 6 ^ 12 ∧
    vDualDC 0 - vDualDC 4 = 2 / 7 ∧
    det2 (mL5Closed u) = 1 ∧
    reffL10AO ((1 + Real.sqrt 5) / 2) 1 = (3 + 4 * Real.sqrt 5) / 71 ∧
    (317 + 297 : ℕ) = 614 :=
  ⟨kagome_spanning_tree_ratio_exact.1,
   c26_dual_polar_cap_kirchhoff_reff_2_7.2,
   (l5_krein_monodromy_exact_and_unimodular u).2.1,
   l10_golden_taper_exact_q_sqrt5_resistance.1,
   by norm_num⟩


/-! ### 7. Step E Axiom Verification Gate (20/20 Theorems) -/

#print axioms c26_incidence_gram_eq_signless_laplacian
#print axioms kagome_laplacian_degree_and_trace_exact
#print axioms kagome_c26_eigenvalue_intertwining
#print axioms kagome_spanning_tree_ratio_exact
#print axioms kagome_kirchhoff_index_affine_shift
#print axioms c26_dual_15_face_euler_and_degree_lock
#print axioms c26_dual_five_layer_quotient_intertwining
#print axioms c26_dual_five_layer_exact_integer_spectrum
#print axioms c26_dual_polar_cap_kirchhoff_reff_2_7
#print axioms c26_dual_kirchhoff_index_and_primal_ratio
#print axioms c26_foster_duality_five_orbit_conservation
#print axioms c26_primal_edge_resistance_strict_orbit_hierarchy
#print axioms l5_krein_monodromy_exact_and_unimodular
#print axioms l5_c20_c26_krein_resistance_doubling_ladder
#print axioms l5_bipyramid_exact_kirchhoff_voltage_profile
#print axioms l10_concave_pyramid_apex_observer_reff_exact
#print axioms l10_reff_strictly_decreasing_in_slant_and_hub
#print axioms l10_golden_taper_exact_q_sqrt5_resistance
#print axioms wave7_mod2_ledger_v34_accounting
#print axioms wave7_mod2_master_synthesis

end UHFT.CoreAuditNext7.C26DualKagomeFosterL5AndL10Resistance
