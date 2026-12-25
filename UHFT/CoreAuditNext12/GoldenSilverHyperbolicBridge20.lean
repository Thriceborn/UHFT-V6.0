/-
UHFT v5.6.1 — Frozen Tier I Candidate (Wave 12 #1 -> Ledger v66 Target: 652 / 10,591)
Module: UHFT/CoreAuditNext12/GoldenSilverHyperbolicBridge20.lean
Author / Pseudonym: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
License: MIT OR CC0-1.0

Scope & Epistemic Boundary:
  Strictly Tier I finite-dimensional algebra, 2x2 hyperbolic matrix identities,
  quadratic/biquadratic irrationality, polynomial discriminants, and classical
  linear-circuit impedance identities on C20(Ih), C26(D3h), L79, and L9/L10.
  Zero claim of Remark 4.1 derivation, continuum Lorentzian QG, RH/GRH proof,
  or non-classical macroscopic coupling ((F/M_*^2)^2 ~ 1e-98 lab, < 1e-64 bio).
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge

/-! ### 0. Minimal Transparent 2x2 Matrices, Fibonacci Recursion & Elementary Irrationality -/

/-- Minimal 2x2 matrix over a ring/semiring for transparent algebraic proofs. -/
@[ext]
structure Mat2 (α : Type*) where
  a11 : α
  a12 : α
  a21 : α
  a22 : α

def matOne {α : Type*} [Zero α] [One α] : Mat2 α :=
  ⟨1, 0, 0, 1⟩

def matMul {α : Type*} [Add α] [Mul α] (A B : Mat2 α) : Mat2 α :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21,
   A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21,
   A.a21 * B.a12 + A.a22 * B.a22⟩

def matPow {α : Type*} [Zero α] [One α] [Add α] [Mul α] (A : Mat2 α) : ℕ → Mat2 α
  | 0 => matOne
  | n + 1 => matMul (matPow A n) A

def matDet {α : Type*} [Sub α] [Mul α] (A : Mat2 α) : α :=
  A.a11 * A.a22 - A.a12 * A.a21

def matTr {α : Type*} [Add α] (A : Mat2 α) : α :=
  A.a11 + A.a22

def matMetallic {α : Type*} [Zero α] [One α] (k : α) : Mat2 α :=
  ⟨k, 1, 1, 0⟩

def fibZ : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibZ (n + 1) + fibZ n

/-- Exact integer quadratic discriminant `b^2 - 4ac`. -/
def disc2 (a b c : ℤ) : ℤ :=
  b ^ 2 - 4 * a * c

/-- Exact integer cubic discriminant `18abcd - 4b^3 d + b^2 c^2 - 4ac^3 - 27a^2 d^2`. -/
def disc3 (a b c d : ℤ) : ℤ :=
  18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2

private theorem matDet_mul {α : Type*} [CommRing α] (A B : Mat2 α) :
    matDet (matMul A B) = matDet A * matDet B := by
  unfold matDet matMul
  ring

private theorem matDet_pow {α : Type*} [CommRing α] (A : Mat2 α) :
    ∀ n : ℕ, matDet (matPow A n) = (matDet A) ^ n
  | 0 => by
    unfold matPow matOne matDet
    ring
  | n + 1 => by
    unfold matPow
    rw [matDet_mul, matDet_pow A n, pow_succ]

private theorem nat_sq_ne_two_mul_sq (a b : ℕ) (hb : b ≠ 0) : a ^ 2 ≠ 2 * b ^ 2 := by
  intro hsq
  have hmod : a % 2 = 0 := by
    by_contra h1
    have ha : a = 2 * (a / 2) + 1 := by omega
    have hmul : (2 * (a / 2) + 1) ^ 2 = 4 * (a / 2) ^ 2 + 4 * (a / 2) + 1 := by ring
    rw [ha, hmul] at hsq
    omega
  have ha : a = 2 * (a / 2) := by omega
  set k := a / 2
  have hbk : b ^ 2 = 2 * k ^ 2 := by
    have hsq' := hsq
    rw [ha] at hsq'
    nlinarith
  have hk0 : k ≠ 0 := by
    intro hk
    rw [hk] at hbk
    nlinarith
  have hb1 : 1 ≤ b := by omega
  have hsq_lt : b ^ 2 < a ^ 2 := by nlinarith
  have hlt : b < a := by
    by_contra hle
    have hab : a ≤ b := by omega
    nlinarith
  exact nat_sq_ne_two_mul_sq b k hk0 hbk
termination_by a

private theorem nat_sq_ne_five_mul_sq (a b : ℕ) (hb : b ≠ 0) : a ^ 2 ≠ 5 * b ^ 2 := by
  intro hsq
  have hmod : a % 5 = 0 := by
    have hcases : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4
    · exact h0
    · exfalso
      have ha : a = 5 * (a / 5) + 1 := by omega
      have hmul : (5 * (a / 5) + 1) ^ 2 = 25 * (a / 5) ^ 2 + 10 * (a / 5) + 1 := by ring
      rw [ha, hmul] at hsq
      omega
    · exfalso
      have ha : a = 5 * (a / 5) + 2 := by omega
      have hmul : (5 * (a / 5) + 2) ^ 2 = 25 * (a / 5) ^ 2 + 20 * (a / 5) + 4 := by ring
      rw [ha, hmul] at hsq
      omega
    · exfalso
      have ha : a = 5 * (a / 5) + 3 := by omega
      have hmul : (5 * (a / 5) + 3) ^ 2 = 25 * (a / 5) ^ 2 + 30 * (a / 5) + 9 := by ring
      rw [ha, hmul] at hsq
      omega
    · exfalso
      have ha : a = 5 * (a / 5) + 4 := by omega
      have hmul : (5 * (a / 5) + 4) ^ 2 = 25 * (a / 5) ^ 2 + 40 * (a / 5) + 16 := by ring
      rw [ha, hmul] at hsq
      omega
  have ha : a = 5 * (a / 5) := by omega
  set k := a / 5
  have hbk : b ^ 2 = 5 * k ^ 2 := by
    have hsq' := hsq
    rw [ha] at hsq'
    nlinarith
  have hk0 : k ≠ 0 := by
    intro hk
    rw [hk] at hbk
    nlinarith
  have hb1 : 1 ≤ b := by omega
  have hsq_lt : b ^ 2 < a ^ 2 := by nlinarith
  have hlt : b < a := by
    by_contra hle
    have hab : a ≤ b := by omega
    nlinarith
  exact nat_sq_ne_five_mul_sq b k hk0 hbk
termination_by a

private theorem nat_sq_ne_ten_mul_sq (a b : ℕ) (hb : b ≠ 0) : a ^ 2 ≠ 10 * b ^ 2 := by
  intro hsq
  have hmodA : a % 2 = 0 := by
    by_contra h1
    have ha : a = 2 * (a / 2) + 1 := by omega
    have hmul : (2 * (a / 2) + 1) ^ 2 = 4 * (a / 2) ^ 2 + 4 * (a / 2) + 1 := by ring
    rw [ha, hmul] at hsq
    omega
  have ha : a = 2 * (a / 2) := by omega
  set k := a / 2
  have h2k : 2 * k ^ 2 = 5 * b ^ 2 := by
    have hsq' := hsq
    rw [ha] at hsq'
    nlinarith
  have hmodB : b % 2 = 0 := by
    by_contra h1
    have hb2 : b = 2 * (b / 2) + 1 := by omega
    have hmul : 5 * (2 * (b / 2) + 1) ^ 2 = 20 * (b / 2) ^ 2 + 20 * (b / 2) + 5 := by ring
    rw [hb2, hmul] at h2k
    omega
  have hb2 : b = 2 * (b / 2) := by omega
  set j := b / 2
  have hkj : k ^ 2 = 10 * j ^ 2 := by
    have h2k' := h2k
    rw [hb2] at h2k'
    nlinarith
  have hj0 : j ≠ 0 := by omega
  have hk0 : k ≠ 0 := by
    intro hk
    rw [hk] at hkj
    nlinarith
  have hlt : k < a := by omega
  exact nat_sq_ne_ten_mul_sq k j hj0 hkj
termination_by a

private theorem rat_sq_ne_nat (d : ℕ) (hno : ∀ a b : ℕ, b ≠ 0 → a ^ 2 ≠ d * b ^ 2)
    (q : ℚ) : (q : ℝ) ^ 2 ≠ (d : ℝ) := by
  intro h
  have h' : ((q ^ 2 : ℚ) : ℝ) = ((d : ℚ) : ℝ) := by
    push_cast
    exact h
  have hq : q ^ 2 = (d : ℚ) := Rat.cast_injective h'
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.num : ℚ) ^ 2 = (d : ℚ) * (q.den : ℚ) ^ 2 := by
    have hqeq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    rw [← hqeq, div_pow] at hq
    have hden2 : (q.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    exact (div_eq_iff hden2).mp hq
  have hmul' : ((q.num ^ 2 : ℤ) : ℚ) = (((d : ℤ) * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
    push_cast
    exact hmul
  have hint : q.num ^ 2 = (d : ℤ) * (q.den : ℤ) ^ 2 := Int.cast_injective hmul'
  have hex : ∃ n : ℕ, (n : ℤ) ^ 2 = q.num ^ 2 := by
    by_cases h0 : 0 ≤ q.num
    · exact ⟨q.num.toNat, by have : (q.num.toNat : ℤ) = q.num := by omega; rw [this]⟩
    · exact ⟨(-q.num).toNat, by have : ((-q.num).toNat : ℤ) = -q.num := by omega; rw [this]; ring⟩
  rcases hex with ⟨n, hn⟩
  rw [← hn] at hint
  have hint' : ((n ^ 2 : ℕ) : ℤ) = ((d * q.den ^ 2 : ℕ) : ℤ) := by
    push_cast
    exact hint
  have hnat : n ^ 2 = d * q.den ^ 2 := Int.ofNat.inj hint'
  exact hno n q.den q.den_nz hnat

noncomputable section

/-- Metallic mean `mu_k = (k + sqrt(k^2 + 4)) / 2`. -/
def metallicMean (k : ℝ) : ℝ := (k + Real.sqrt (k ^ 2 + 4)) / 2

/-- Conjugate metallic root `mubar_k = (k - sqrt(k^2 + 4)) / 2`. -/
def metallicConj (k : ℝ) : ℝ := (k - Real.sqrt (k ^ 2 + 4)) / 2

/-- Golden ratio `phi = (1 + sqrt 5) / 2`. -/
def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- Critical star-hub coupling `w_crit = sqrt 2 - 1`. -/
def wCrit : ℝ := Real.sqrt 2 - 1

/-- Silver ratio `delta_S = 1 + sqrt 2 = w_crit⁻¹`. -/
def deltaS : ℝ := 1 + Real.sqrt 2

/-- Apex-to-observer effective resistance on `L10(w_s, w)`. -/
def rEffL10 (ws w : ℝ) : ℝ := (w + ws) / (w * (9 * ws + w))

/-- `C26(D3h)` chiral `E'` cubic factor `x^3 - 7x^2 + 12x - 5`. -/
def polyEp (x : ℝ) : ℝ := x ^ 3 - 7 * x ^ 2 + 12 * x - 5

/-! ### 1. Sector A — Unified Metallic-Mean Hyperbolic Family `M_k` (T01–T05) -/

/-- T01: Orientation-reversing metallic matrix `M_k` has `det = -1`, `tr = k`,
    and conjugate roots `(mu_k, -mu_k⁻¹)` annihilating `x^2 - k x - 1`. -/
theorem metallic_mat_det_trace_and_conjugate_roots (k : ℝ) :
    let M := matMetallic k
    let μ := metallicMean k
    let μbar := metallicConj k
    matDet M = -1 ∧
    matTr M = k ∧
    μ + μbar = k ∧
    μ * μbar = -1 ∧
    μ ≠ 0 ∧
    μbar = -μ⁻¹ ∧
    μ ^ 2 - k * μ - 1 = 0 ∧
    μbar ^ 2 - k * μbar - 1 = 0 := by
  dsimp only [matMetallic, metallicMean, metallicConj, matDet, matTr]
  have hpos : 0 ≤ k ^ 2 + 4 := by nlinarith
  have hsq : Real.sqrt (k ^ 2 + 4) ^ 2 = k ^ 2 + 4 := Real.sq_sqrt hpos
  have hprod : ((k + Real.sqrt (k ^ 2 + 4)) / 2) * ((k - Real.sqrt (k ^ 2 + 4)) / 2) = -1 := by
    calc
      ((k + Real.sqrt (k ^ 2 + 4)) / 2) * ((k - Real.sqrt (k ^ 2 + 4)) / 2)
          = (k ^ 2 - Real.sqrt (k ^ 2 + 4) ^ 2) / 4 := by ring
      _ = (k ^ 2 - (k ^ 2 + 4)) / 4 := by rw [hsq]
      _ = -1 := by ring
  have hμne : (k + Real.sqrt (k ^ 2 + 4)) / 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    norm_num at hprod
  refine ⟨by ring, by ring, by ring, hprod, hμne, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hμne
    rw [hprod, mul_neg, mul_inv_cancel₀ hμne]
  · calc
      ((k + Real.sqrt (k ^ 2 + 4)) / 2) ^ 2 - k * ((k + Real.sqrt (k ^ 2 + 4)) / 2) - 1
          = (Real.sqrt (k ^ 2 + 4) ^ 2 - (k ^ 2 + 4)) / 4 := by ring
      _ = 0 := by rw [hsq]; ring
  · calc
      ((k - Real.sqrt (k ^ 2 + 4)) / 2) ^ 2 - k * ((k - Real.sqrt (k ^ 2 + 4)) / 2) - 1
          = (Real.sqrt (k ^ 2 + 4) ^ 2 - (k ^ 2 + 4)) / 4 := by ring
      _ = 0 := by rw [hsq]; ring

/-- T02: Positive hyperbolic square `M_k^2` has `det = +1`, `tr = k^2 + 2`,
    alternating determinant `det(M_k^n) = (-1)^n`, and squared roots `(mu_k^2, mu_k⁻²)`. -/
theorem metallic_mat_square_and_det_alternation (k : ℝ) (n : ℕ) :
    let M := matMetallic k
    let M2 := matPow M 2
    let μ := metallicMean k
    M2 = ⟨k ^ 2 + 1, k, k, 1⟩ ∧
    matDet M2 = 1 ∧
    matTr M2 = k ^ 2 + 2 ∧
    matDet (matPow M n) = (-1 : ℝ) ^ n ∧
    (μ ^ 2) ^ 2 - (k ^ 2 + 2) * (μ ^ 2) + 1 = 0 ∧
    (μ⁻¹ ^ 2) ^ 2 - (k ^ 2 + 2) * (μ⁻¹ ^ 2) + 1 = 0 := by
  have h1 := metallic_mat_det_trace_and_conjugate_roots k
  have hM2 : matPow (matMetallic k) 2 = ⟨k ^ 2 + 1, k, k, 1⟩ := by
    unfold matPow matOne matMul matMetallic
    ext <;> ring
  have hdet : matDet (matPow (matMetallic k) n) = (-1 : ℝ) ^ n := by
    rw [matDet_pow, h1.1]
  have hμbar_sq : (metallicMean k)⁻¹ ^ 2 = (metallicConj k) ^ 2 := by
    rw [h1.2.2.2.2.2.1]; ring
  refine ⟨hM2, ?_, ?_, hdet, ?_, ?_⟩
  · rw [hM2]; unfold matDet; ring
  · rw [hM2]; unfold matTr; ring
  · calc
      (metallicMean k ^ 2) ^ 2 - (k ^ 2 + 2) * metallicMean k ^ 2 + 1
          = (metallicMean k ^ 2 - k * metallicMean k - 1) *
              (metallicMean k ^ 2 + k * metallicMean k - 1) := by ring
      _ = 0 := by rw [h1.2.2.2.2.2.2.1]; ring
  · rw [hμbar_sq]
    calc
      (metallicConj k ^ 2) ^ 2 - (k ^ 2 + 2) * metallicConj k ^ 2 + 1
          = (metallicConj k ^ 2 - k * metallicConj k - 1) *
              (metallicConj k ^ 2 + k * metallicConj k - 1) := by ring
      _ = 0 := by rw [h1.2.2.2.2.2.2.2]; ring

/-- T03: Exact Fibonacci matrix power `M_1^(n+1)` over `ℤ`, Cassini's alternating
    sign law `F_{n+2} F_n - F_{n+1}^2 = (-1)^(n+1)`, and golden eigen-pair of `M_1`. -/
theorem fibonacci_matrix_power_and_cassini_bracket (n : ℕ) :
    matPow (matMetallic (1 : ℤ)) (n + 1) =
      ⟨fibZ (n + 2), fibZ (n + 1), fibZ (n + 1), fibZ n⟩ ∧
    fibZ (n + 2) * fibZ n - fibZ (n + 1) ^ 2 = (-1 : ℤ) ^ (n + 1) ∧
    (1 * phi + 1 * 1 = phi * phi ∧ 1 * phi + 0 * 1 = phi * 1) ∧
    (1 * (-phi⁻¹) + 1 * 1 = (-phi⁻¹) * (-phi⁻¹) ∧ 1 * (-phi⁻¹) + 0 * 1 = (-phi⁻¹) * 1) := by
  have hpow : ∀ m : ℕ, matPow (matMetallic (1 : ℤ)) (m + 1) =
      ⟨fibZ (m + 2), fibZ (m + 1), fibZ (m + 1), fibZ m⟩ := by
    intro m
    induction m with
    | zero =>
      simp [matPow, matOne, matMul, matMetallic, fibZ]
    | succ m ih =>
      show matMul (matPow (matMetallic (1 : ℤ)) (m + 1)) (matMetallic (1 : ℤ)) = _
      rw [ih]
      unfold matMul matMetallic
      ext
      · simp only [fibZ]; ring
      · ring
      · simp only [fibZ]; ring
      · ring
  have hcass : fibZ (n + 2) * fibZ n - fibZ (n + 1) ^ 2 = (-1 : ℤ) ^ (n + 1) := by
    have hd := matDet_pow (matMetallic (1 : ℤ)) (n + 1)
    rw [hpow n] at hd
    have hd1 : matDet (matMetallic (1 : ℤ)) = -1 := by unfold matDet matMetallic; ring
    rw [hd1] at hd
    unfold matDet at hd
    linarith
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi2 : phi ^ 2 = phi + 1 := by
    unfold phi
    calc
      ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 := by ring
      _ = (1 + 2 * Real.sqrt 5 + 5) / 4 := by rw [h5]
      _ = (1 + Real.sqrt 5) / 2 + 1 := by ring
  have hphi_ne : phi ≠ 0 := by
    unfold phi
    have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  refine ⟨hpow n, hcass, ⟨by linarith [hphi2], by ring⟩, ⟨?_, by ring⟩⟩
  field_simp [hphi_ne]
  linarith [hphi2]

/-- T04: At `k = 1`, `2 M_1^2` reproduces the exact icosahedral dodecahedron `C20(Ih)`
    fundamental gap `3 - sqrt 5 = 2 phi⁻²`, UV ceiling `3 + sqrt 5 = 2 phi^2`,
    exact ratio `phi^4 = (7 + 3 sqrt 5)/2`, and quadratic `x^2 - 6x + 4 = 0`. -/
theorem golden_k1_c20_spectral_bounds_exact :
    let ν1 := 3 - Real.sqrt 5
    let νmax := 3 + Real.sqrt 5
    metallicMean 1 = phi ∧
    2 * phi⁻¹ ^ 2 = ν1 ∧
    2 * phi ^ 2 = νmax ∧
    νmax / ν1 = phi ^ 4 ∧
    phi ^ 4 = (7 + 3 * Real.sqrt 5) / 2 ∧
    ν1 ^ 2 - 6 * ν1 + 4 = 0 ∧
    νmax ^ 2 - 6 * νmax + 4 = 0 ∧
    ν1 * νmax = 4 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_ne : phi ≠ 0 := by
    unfold phi
    have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  have hν1_ne : 3 - Real.sqrt 5 ≠ 0 := by
    intro h0
    have : Real.sqrt 5 = 3 := by linarith
    nlinarith [h5]
  have h1 : metallicMean 1 = phi := by
    unfold metallicMean phi
    norm_num
  have h2 : 2 * phi ^ 2 = 3 + Real.sqrt 5 := by
    unfold phi
    calc
      2 * ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 2 := by ring
      _ = (1 + 2 * Real.sqrt 5 + 5) / 2 := by rw [h5]
      _ = 3 + Real.sqrt 5 := by ring
  have h3 : 2 * phi⁻¹ ^ 2 = 3 - Real.sqrt 5 := by
    have hmul : (3 + Real.sqrt 5) * (3 - Real.sqrt 5) = 4 := by nlinarith [h5]
    field_simp [hphi_ne]
    have hlin : 2 * ((3 - Real.sqrt 5) * phi ^ 2) = (3 - Real.sqrt 5) * (2 * phi ^ 2) := by ring
    rw [h2] at hlin
    linarith
  have h4 : phi ^ 4 = (7 + 3 * Real.sqrt 5) / 2 := by
    have hsq : phi ^ 2 = (3 + Real.sqrt 5) / 2 := by linarith [h2]
    calc
      phi ^ 4 = (phi ^ 2) ^ 2 := by ring
      _ = ((3 + Real.sqrt 5) / 2) ^ 2 := by rw [hsq]
      _ = (9 + 6 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 := by ring
      _ = (9 + 6 * Real.sqrt 5 + 5) / 4 := by rw [h5]
      _ = (7 + 3 * Real.sqrt 5) / 2 := by ring
  have h5r : (3 + Real.sqrt 5) / (3 - Real.sqrt 5) = phi ^ 4 := by
    rw [h4]
    field_simp [hν1_ne]
    nlinarith [h5]
  refine ⟨h1, h3, h2, h5r, h4, ?_, ?_, ?_⟩
  · nlinarith [h5]
  · nlinarith [h5]
  · nlinarith [h5]

/-- T05: At `k = 2`, `M_2^2` reproduces the exact 3-regular Ramanujan Laplacian window
    `[w_crit^2, w_crit⁻²] = [3 - 2 sqrt 2, 3 + 2 sqrt 2]` with `w_crit = delta_S⁻¹`. -/
theorem silver_k2_ramanujan_window_exact :
    metallicMean 2 = deltaS ∧
    wCrit * deltaS = 1 ∧
    wCrit = deltaS⁻¹ ∧
    wCrit ^ 2 = 3 - 2 * Real.sqrt 2 ∧
    deltaS ^ 2 = 3 + 2 * Real.sqrt 2 ∧
    (3 - 2 * Real.sqrt 2) ^ 2 - 6 * (3 - 2 * Real.sqrt 2) + 1 = 0 ∧
    (3 + 2 * Real.sqrt 2) ^ 2 - 6 * (3 + 2 * Real.sqrt 2) + 1 = 0 ∧
    (3 - 2 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    have h8eq : (8 : ℝ) = 4 * 2 := by norm_num
    rw [h8eq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) 2]
    have h4 : Real.sqrt 4 = 2 := by
      have hsq : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [← hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4]
  have hm2 : metallicMean 2 = deltaS := by
    unfold metallicMean deltaS
    have h24 : (2 : ℝ) ^ 2 + 4 = 8 := by norm_num
    rw [h24, h8]
    ring
  have hprod : wCrit * deltaS = 1 := by
    unfold wCrit deltaS
    nlinarith [h2]
  have hdne : deltaS ≠ 0 := by
    unfold deltaS
    linarith [Real.sqrt_nonneg 2]
  have hinv : wCrit = deltaS⁻¹ := by
    apply mul_right_cancel₀ hdne
    rw [hprod, inv_mul_cancel₀ hdne]
  refine ⟨hm2, hprod, hinv, ?_, ?_, ?_, ?_, ?_⟩
  · unfold wCrit; nlinarith [h2]
  · unfold deltaS; nlinarith [h2]
  · nlinarith [h2]
  · nlinarith [h2]
  · nlinarith [h2]

/-! ### 2. Sector B — Silver `M_2` Lock on `C26(D3h)`, `L79`, and Testbed 2B (T06–T09) -/

/-- T06: Exact octagonal shift `I + M_2` (`2 ± sqrt 2`), `C26` silver shift `3I + M_2`
    (`Q_silver(nu) = nu^2 - 8 nu + 14`, roots `4 ± sqrt 2`), and adjacency reflection
    `x = 3 - nu` placing `w_crit` (HOMO) and `-delta_S` inside `Spec(A26)`. -/
theorem c26_octagonal_silver_shift_and_homo_lock (x : ℝ) :
    ((2 - Real.sqrt 2) ^ 2 - 4 * (2 - Real.sqrt 2) + 2 = 0) ∧
    ((2 + Real.sqrt 2) ^ 2 - 4 * (2 + Real.sqrt 2) + 2 = 0) ∧
    ((4 - Real.sqrt 2) ^ 2 - 8 * (4 - Real.sqrt 2) + 14 = 0) ∧
    ((4 + Real.sqrt 2) ^ 2 - 8 * (4 + Real.sqrt 2) + 14 = 0) ∧
    ((3 - x) ^ 2 - 8 * (3 - x) + 14 = x ^ 2 + 2 * x - 1) ∧
    (wCrit ^ 2 + 2 * wCrit - 1 = 0) ∧
    ((-deltaS) ^ 2 + 2 * (-deltaS) - 1 = 0) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨by nlinarith [h2], by nlinarith [h2], by nlinarith [h2], by nlinarith [h2],
    by ring, ?_, ?_⟩
  · unfold wCrit; nlinarith [h2]
  · unfold deltaS; nlinarith [h2]

/-- T07: Exact star-hub Ramanujan headroom `(3 + 2 sqrt 2) - (4 + sqrt 2) = w_crit`,
    necessary-and-sufficient bound `0 ≤ w ≤ w_crit` on `L79_star`, and HOMO lift
    `(4 - sqrt 2) + w_crit = 3`. -/
theorem c26_ramanujan_confinement_and_l79_wcrit_headroom (w : ℝ) :
    (3 + 2 * Real.sqrt 2) - (4 + Real.sqrt 2) = wCrit ∧
    ((0 ≤ w ∧ (4 + Real.sqrt 2) + w ≤ 3 + 2 * Real.sqrt 2) ↔ (0 ≤ w ∧ w ≤ wCrit)) ∧
    (4 - Real.sqrt 2) + wCrit = 3 := by
  unfold wCrit
  refine ⟨by ring, ?_, by ring⟩
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- T08: Finite Ihara Graph-RH discriminant negativity: for every `x` with
    `3 - x ∈ (3 - 2 sqrt 2, 3 + 2 sqrt 2)`, `x^2 - 8 < 0` (putting poles on `|u| = 1/sqrt 2`),
    explicitly satisfied by both silver adjacency eigenvalues `w_crit` and `-delta_S`. -/
theorem c26_ihara_graph_rh_discriminant_strict_neg :
    (∀ x : ℝ, 3 - 2 * Real.sqrt 2 < 3 - x → 3 - x < 3 + 2 * Real.sqrt 2 → x ^ 2 - 8 < 0) ∧
    wCrit ^ 2 - 8 < 0 ∧
    (-deltaS) ^ 2 - 8 < 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2lt2 : Real.sqrt 2 < 2 := by nlinarith [h2, h2pos]
  refine ⟨?_, ?_, ?_⟩
  · intro x hlo hhi
    have hx1 : -2 * Real.sqrt 2 < x := by linarith
    have hx2 : x < 2 * Real.sqrt 2 := by linarith
    nlinarith [h2]
  · unfold wCrit; nlinarith [h2, h2pos]
  · unfold deltaS; nlinarith [h2, h2lt2]

/-- T09: Testbed 2B 6D `A2' + A1''` silver `PT` radicals `g1 = sqrt(8 - 2 sqrt 14)` and
    `g2 = sqrt(8 + 2 sqrt 14)` equal `sqrt(4 + sqrt 2) ∓ sqrt(4 - sqrt 2)`, annihilate
    `g^4 - 16 g^2 + 8`, and satisfy the quadruple invariant `g1 * g2 = 2 sqrt 2 = w_crit + w_crit⁻¹`. -/
theorem testbed2b_silver_pt_radical_and_quadruple_invariant :
    let g1 := Real.sqrt (8 - 2 * Real.sqrt 14)
    let g2 := Real.sqrt (8 + 2 * Real.sqrt 14)
    g1 = Real.sqrt (4 + Real.sqrt 2) - Real.sqrt (4 - Real.sqrt 2) ∧
    g2 = Real.sqrt (4 + Real.sqrt 2) + Real.sqrt (4 - Real.sqrt 2) ∧
    g1 ^ 4 - 16 * g1 ^ 2 + 8 = 0 ∧
    g2 ^ 4 - 16 * g2 ^ 2 + 8 = 0 ∧
    g1 * g2 = 2 * Real.sqrt 2 ∧
    wCrit + wCrit⁻¹ = 2 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have h2nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h14nn : 0 ≤ Real.sqrt 14 := Real.sqrt_nonneg 14
  have h4p_nn : 0 ≤ 4 + Real.sqrt 2 := by linarith
  have h4m_nn : 0 ≤ 4 - Real.sqrt 2 := by nlinarith [h2, h2nn]
  have h8m_nn : 0 ≤ 8 - 2 * Real.sqrt 14 := by nlinarith [h14, h14nn]
  have h8p_nn : 0 ≤ 8 + 2 * Real.sqrt 14 := by linarith
  have hsq4p : Real.sqrt (4 + Real.sqrt 2) ^ 2 = 4 + Real.sqrt 2 := Real.sq_sqrt h4p_nn
  have hsq4m : Real.sqrt (4 - Real.sqrt 2) ^ 2 = 4 - Real.sqrt 2 := Real.sq_sqrt h4m_nn
  have hsq8m : Real.sqrt (8 - 2 * Real.sqrt 14) ^ 2 = 8 - 2 * Real.sqrt 14 := Real.sq_sqrt h8m_nn
  have hsq8p : Real.sqrt (8 + 2 * Real.sqrt 14) ^ 2 = 8 + 2 * Real.sqrt 14 := Real.sq_sqrt h8p_nn
  have hmul4 : Real.sqrt (4 + Real.sqrt 2) * Real.sqrt (4 - Real.sqrt 2) = Real.sqrt 14 := by
    rw [← Real.sqrt_mul h4p_nn (4 - Real.sqrt 2)]
    have hprod : (4 + Real.sqrt 2) * (4 - Real.sqrt 2) = 14 := by nlinarith [h2]
    rw [hprod]
  have hdiff_nn : 0 ≤ Real.sqrt (4 + Real.sqrt 2) - Real.sqrt (4 - Real.sqrt 2) := by
    have : Real.sqrt (4 - Real.sqrt 2) ≤ Real.sqrt (4 + Real.sqrt 2) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  have hsum_nn : 0 ≤ Real.sqrt (4 + Real.sqrt 2) + Real.sqrt (4 - Real.sqrt 2) := by
    linarith [Real.sqrt_nonneg (4 + Real.sqrt 2), Real.sqrt_nonneg (4 - Real.sqrt 2)]
  have hg1 : Real.sqrt (8 - 2 * Real.sqrt 14) =
      Real.sqrt (4 + Real.sqrt 2) - Real.sqrt (4 - Real.sqrt 2) := by
    have hsq_eq : Real.sqrt (8 - 2 * Real.sqrt 14) ^ 2 =
        (Real.sqrt (4 + Real.sqrt 2) - Real.sqrt (4 - Real.sqrt 2)) ^ 2 := by
      rw [hsq8m]
      calc
        8 - 2 * Real.sqrt 14
            = (4 + Real.sqrt 2) + (4 - Real.sqrt 2) - 2 * Real.sqrt 14 := by ring
        _ = Real.sqrt (4 + Real.sqrt 2) ^ 2 + Real.sqrt (4 - Real.sqrt 2) ^ 2 -
              2 * (Real.sqrt (4 + Real.sqrt 2) * Real.sqrt (4 - Real.sqrt 2)) := by
            rw [hsq4p, hsq4m, hmul4]
        _ = (Real.sqrt (4 + Real.sqrt 2) - Real.sqrt (4 - Real.sqrt 2)) ^ 2 := by ring
    nlinarith [Real.sqrt_nonneg (8 - 2 * Real.sqrt 14), hdiff_nn, hsq_eq]
  have hg2 : Real.sqrt (8 + 2 * Real.sqrt 14) =
      Real.sqrt (4 + Real.sqrt 2) + Real.sqrt (4 - Real.sqrt 2) := by
    have hsq_eq : Real.sqrt (8 + 2 * Real.sqrt 14) ^ 2 =
        (Real.sqrt (4 + Real.sqrt 2) + Real.sqrt (4 - Real.sqrt 2)) ^ 2 := by
      rw [hsq8p]
      calc
        8 + 2 * Real.sqrt 14
            = (4 + Real.sqrt 2) + (4 - Real.sqrt 2) + 2 * Real.sqrt 14 := by ring
        _ = Real.sqrt (4 + Real.sqrt 2) ^ 2 + Real.sqrt (4 - Real.sqrt 2) ^ 2 +
              2 * (Real.sqrt (4 + Real.sqrt 2) * Real.sqrt (4 - Real.sqrt 2)) := by
            rw [hsq4p, hsq4m, hmul4]
        _ = (Real.sqrt (4 + Real.sqrt 2) + Real.sqrt (4 - Real.sqrt 2)) ^ 2 := by ring
    nlinarith [Real.sqrt_nonneg (8 + 2 * Real.sqrt 14), hsum_nn, hsq_eq]
  have hprod_g : Real.sqrt (8 - 2 * Real.sqrt 14) * Real.sqrt (8 + 2 * Real.sqrt 14) =
      2 * Real.sqrt 2 := by
    have hsq_p : (Real.sqrt (8 - 2 * Real.sqrt 14) * Real.sqrt (8 + 2 * Real.sqrt 14)) ^ 2 =
        (2 * Real.sqrt 2) ^ 2 := by
      calc
        (Real.sqrt (8 - 2 * Real.sqrt 14) * Real.sqrt (8 + 2 * Real.sqrt 14)) ^ 2
            = Real.sqrt (8 - 2 * Real.sqrt 14) ^ 2 * Real.sqrt (8 + 2 * Real.sqrt 14) ^ 2 := by ring
        _ = (8 - 2 * Real.sqrt 14) * (8 + 2 * Real.sqrt 14) := by rw [hsq8m, hsq8p]
        _ = 64 - 4 * Real.sqrt 14 ^ 2 := by ring
        _ = 64 - 4 * 14 := by rw [h14]
        _ = 4 * Real.sqrt 2 ^ 2 := by rw [h2]; ring
        _ = (2 * Real.sqrt 2) ^ 2 := by ring
    have hnn_lhs : 0 ≤ Real.sqrt (8 - 2 * Real.sqrt 14) * Real.sqrt (8 + 2 * Real.sqrt 14) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [hnn_lhs, h2nn, hsq_p]
  have hwne : wCrit ≠ 0 := by
    unfold wCrit
    have : 1 < Real.sqrt 2 := by nlinarith [h2, h2nn]
    linarith
  have hwinv : wCrit + wCrit⁻¹ = 2 * Real.sqrt 2 := by
    field_simp [hwne]
    unfold wCrit
    nlinarith [h2]
  refine ⟨hg1, hg2, ?_, ?_, hprod_g, hwinv⟩
  · have h4 : Real.sqrt (8 - 2 * Real.sqrt 14) ^ 4 = (8 - 2 * Real.sqrt 14) ^ 2 := by
      calc
        Real.sqrt (8 - 2 * Real.sqrt 14) ^ 4 = (Real.sqrt (8 - 2 * Real.sqrt 14) ^ 2) ^ 2 := by ring
        _ = (8 - 2 * Real.sqrt 14) ^ 2 := by rw [hsq8m]
    rw [h4, hsq8m]
    nlinarith [h14]
  · have h4 : Real.sqrt (8 + 2 * Real.sqrt 14) ^ 4 = (8 + 2 * Real.sqrt 14) ^ 2 := by
      calc
        Real.sqrt (8 + 2 * Real.sqrt 14) ^ 4 = (Real.sqrt (8 + 2 * Real.sqrt 14) ^ 2) ^ 2 := by ring
        _ = (8 + 2 * Real.sqrt 14) ^ 2 := by rw [hsq8p]
    rw [h4, hsq8p]
    nlinarith [h14]

/-! ### 3. Sector C — `L9 / L10` Concave Pyramid: Kepler Uniqueness & Golden Non-Trapping (T10–T15) -/

/-- T10: Kepler right-triangle uniqueness (`a0^2 + (a0 sqrt ws)^2 = (a0 ws)^2 <-> ws = phi`),
    `L9` axial clearance threshold (`9 ws > 4 + ws <-> ws > 1/2`), and exact golden axial
    separation ratio `9 phi / (4 + phi) = (9 + 18 sqrt 5) / 19 > 5 / 2`. -/
theorem kepler_triangle_unique_golden_and_axial_clearance (a0 ws : ℝ)
    (ha : 0 < a0) (hws : 0 < ws) :
    (a0 ^ 2 + (a0 * Real.sqrt ws) ^ 2 = (a0 * ws) ^ 2 ↔ ws = phi) ∧
    (9 * ws > 4 + ws ↔ ws > 1 / 2) ∧
    (9 * phi / (4 + phi) = (9 + 18 * Real.sqrt 5) / 19) ∧
    ((5 : ℝ) / 2 < 9 * phi / (4 + phi)) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hphi_pos : 0 < phi := by unfold phi; linarith
  have hden : 4 + phi ≠ 0 := by linarith
  have hratio : 9 * phi / (4 + phi) = (9 + 18 * Real.sqrt 5) / 19 := by
    field_simp [hden]
    unfold phi
    nlinarith [h5]
  have hgt : (5 : ℝ) / 2 < 9 * phi / (4 + phi) := by
    rw [hratio]
    have h5gt : (22 : ℝ) / 10 < Real.sqrt 5 := by nlinarith [h5, h5nn]
    linarith
  refine ⟨?_, by constructor <;> intro h <;> linarith, hratio, hgt⟩
  have hsq_ws : Real.sqrt ws ^ 2 = ws := Real.sq_sqrt (le_of_lt hws)
  have ha2 : a0 ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha)
  constructor
  · intro heq
    have hquad : ws ^ 2 - ws - 1 = 0 := by
      have hfactor : a0 ^ 2 * (ws ^ 2 - ws - 1) = 0 := by
        have h1 : (a0 * Real.sqrt ws) ^ 2 = a0 ^ 2 * ws := by
          calc
            (a0 * Real.sqrt ws) ^ 2 = a0 ^ 2 * Real.sqrt ws ^ 2 := by ring
            _ = a0 ^ 2 * ws := by rw [hsq_ws]
        nlinarith [heq, h1]
      exact (mul_eq_zero.mp hfactor).resolve_left ha2
    have hsq2 : (2 * ws - 1) ^ 2 = Real.sqrt 5 ^ 2 := by nlinarith [hquad, h5]
    have h2ws : 2 * ws - 1 = Real.sqrt 5 := by
      have hws_gt : 1 < ws := by nlinarith [hquad, hws]
      nlinarith [hsq2, h5nn, hws_gt]
    unfold phi
    linarith
  · intro hEq
    subst hEq
    have hphi2 : phi ^ 2 = phi + 1 := by
      unfold phi
      nlinarith [h5]
    have h1 : (a0 * Real.sqrt phi) ^ 2 = a0 ^ 2 * phi := by
      calc
        (a0 * Real.sqrt phi) ^ 2 = a0 ^ 2 * Real.sqrt phi ^ 2 := by ring
        _ = a0 ^ 2 * phi := by rw [hsq_ws]
    nlinarith [h1, hphi2]

/-- T11: Silver failure and integer trapping on `L9`:
    (i) at lower silver `w_crit`, axial focusing fails (`9 w_crit < 4 + w_crit`) and
        the lowest `E` mode collapses rationally to `1`;
    (ii) at upper silver `delta_S`, the lowest `E` mode collapses rationally to `3`;
    (iii) integer tapers `1, 2` produce exact rational harmonic locks (`3`, `3`, `9/2`). -/
theorem l9_silver_failure_and_rational_collapse :
    9 * wCrit < 4 + wCrit ∧
    2 - Real.sqrt 2 + wCrit = 1 ∧
    2 - Real.sqrt 2 + deltaS = 3 ∧
    (9 * (1 : ℝ)) / (2 + 1) = 3 ∧
    (9 * (2 : ℝ)) / (4 + 2) = 3 ∧
    (9 * (2 : ℝ)) / (2 + 2) = 9 / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h2lt : Real.sqrt 2 < 3 / 2 := by nlinarith [h2, h2nn]
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · unfold wCrit; linarith
  · unfold wCrit; ring
  · unfold deltaS; ring

/-- T12: Exact `ℚ`-linear independence of `{1, sqrt 2, sqrt 5}` over `ℝ`. -/
theorem q_linear_independence_one_sqrt2_sqrt5 (a b c : ℚ)
    (h : (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 5 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hmul10 : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) 5]
    norm_num
  by_cases hb : b = 0
  · subst hb
    simp only [Rat.cast_zero, zero_mul, add_zero] at h
    by_cases hc : c = 0
    · subst hc
      simp only [Rat.cast_zero, zero_mul, add_zero] at h
      have ha0 : a = 0 := Rat.cast_injective (by simpa using h)
      exact ⟨ha0, rfl, rfl⟩
    · exfalso
      have hcr : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc
      have hsq : ((-a / c : ℚ) : ℝ) ^ 2 = ((5 : ℕ) : ℝ) := by
        push_cast
        have hsqrt5 : Real.sqrt 5 = -(a : ℝ) / (c : ℝ) := by
          field_simp [hcr]
          linarith
        rw [← hsqrt5]
        exact h5
      exact rat_sq_ne_nat 5 nat_sq_ne_five_mul_sq (-a / c) hsq
  · by_cases hc : c = 0
    · exfalso
      subst hc
      simp only [Rat.cast_zero, zero_mul, add_zero] at h
      have hbr : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
      have hsq : ((-a / b : ℚ) : ℝ) ^ 2 = ((2 : ℕ) : ℝ) := by
        push_cast
        have hsqrt2 : Real.sqrt 2 = -(a : ℝ) / (b : ℝ) := by
          field_simp [hbr]
          linarith
        rw [← hsqrt2]
        exact h2
      exact rat_sq_ne_nat 2 nat_sq_ne_two_mul_sq (-a / b) hsq
    · exfalso
      have h2bc_q : (2 * b * c : ℚ) ≠ 0 := by
        intro h0
        rcases mul_eq_zero.mp h0 with h2b | hc0
        · rcases mul_eq_zero.mp h2b with h20 | hb0
          · norm_num at h20
          · exact hb hb0
        · exact hc hc0
      have h2bc_r : (2 * (b : ℝ) * (c : ℝ)) ≠ 0 := by
        have : ((2 * b * c : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h2bc_q
        simpa using this
      have hsq1 : ((b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 5) ^ 2 = (-(a : ℝ)) ^ 2 := by
        have heq : (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 5 = -(a : ℝ) := by linarith
        rw [heq]
      have hrel : 2 * (b : ℝ) * (c : ℝ) * Real.sqrt 10 =
          (a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2 - 5 * (c : ℝ) ^ 2 := by
        have hexp : ((b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 5) ^ 2 =
            (b : ℝ) ^ 2 * Real.sqrt 2 ^ 2 + (c : ℝ) ^ 2 * Real.sqrt 5 ^ 2 +
            2 * (b : ℝ) * (c : ℝ) * (Real.sqrt 2 * Real.sqrt 5) := by ring
        rw [hexp, h2, h5, hmul10] at hsq1
        linarith
      set q : ℚ := (a ^ 2 - 2 * b ^ 2 - 5 * c ^ 2) / (2 * b * c)
      have hsq : (q : ℝ) ^ 2 = ((10 : ℕ) : ℝ) := by
        have hqeq : (q : ℝ) = Real.sqrt 10 := by
          dsimp [q]
          push_cast
          field_simp [h2bc_r]
          linarith
        push_cast
        rw [hqeq]
        exact h10
      exact rat_sq_ne_nat 10 nat_sq_ne_ten_mul_sq q hsq

/-- T13: Complete Golden biquadratic non-trapping on `L9(phi)`: every transverse
    eigenvalue `nu_k(phi)` is strictly positive and irrational, and every axial-to-transverse
    ratio `9 phi / nu_k(phi)` is strictly irrational (zero rational harmonic locking). -/
theorem l9_golden_biquadratic_nontrapping_all_modes :
    (0 < 2 - Real.sqrt 2 + phi ∧ 0 < 2 + phi ∧ 0 < 2 + Real.sqrt 2 + phi ∧ 0 < 4 + phi) ∧
    (∀ q : ℚ, (q : ℝ) ≠ 2 - Real.sqrt 2 + phi) ∧
    (∀ q : ℚ, (q : ℝ) ≠ 2 + phi) ∧
    (∀ q : ℚ, (q : ℝ) ≠ 2 + Real.sqrt 2 + phi) ∧
    (∀ q : ℚ, (q : ℝ) ≠ 4 + phi) ∧
    (∀ q : ℚ, (q : ℝ) ≠ (9 * phi) / (2 - Real.sqrt 2 + phi)) ∧
    (∀ q : ℚ, (q : ℝ) ≠ (9 * phi) / (2 + phi)) ∧
    (∀ q : ℚ, (q : ℝ) ≠ (9 * phi) / (2 + Real.sqrt 2 + phi)) ∧
    (∀ q : ℚ, (q : ℝ) ≠ (9 * phi) / (4 + phi)) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h2lt2 : Real.sqrt 2 < 2 := by nlinarith [h2, h2nn]
  have hphi_pos : 0 < phi := by unfold phi; linarith [Real.sqrt_nonneg 5]
  have hp1 : 0 < 2 - Real.sqrt 2 + phi := by linarith
  have hp2 : 0 < 2 + phi := by linarith
  have hp3 : 0 < 2 + Real.sqrt 2 + phi := by linarith
  have hp4 : 0 < 4 + phi := by linarith
  refine ⟨⟨hp1, hp2, hp3, hp4⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have h0 : ((5 / 2 - q : ℚ) : ℝ) + ((-1 : ℚ) : ℝ) * Real.sqrt 2 + ((1 / 2 : ℚ) : ℝ) * Real.sqrt 5 = 0 := by
      push_cast; unfold phi at hq; linarith
    have hc := (q_linear_independence_one_sqrt2_sqrt5 (5 / 2 - q) (-1) (1 / 2) h0).2.1
    norm_num at hc
  · intro q hq
    have h0 : ((5 / 2 - q : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 2 + ((1 / 2 : ℚ) : ℝ) * Real.sqrt 5 = 0 := by
      push_cast; unfold phi at hq; linarith
    have hc := (q_linear_independence_one_sqrt2_sqrt5 (5 / 2 - q) 0 (1 / 2) h0).2.2
    norm_num at hc
  · intro q hq
    have h0 : ((5 / 2 - q : ℚ) : ℝ) + ((1 : ℚ) : ℝ) * Real.sqrt 2 + ((1 / 2 : ℚ) : ℝ) * Real.sqrt 5 = 0 := by
      push_cast; unfold phi at hq; linarith
    have hc := (q_linear_independence_one_sqrt2_sqrt5 (5 / 2 - q) 1 (1 / 2) h0).2.1
    norm_num at hc
  · intro q hq
    have h0 : ((9 / 2 - q : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 2 + ((1 / 2 : ℚ) : ℝ) * Real.sqrt 5 = 0 := by
      push_cast; unfold phi at hq; linarith
    have hc := (q_linear_independence_one_sqrt2_sqrt5 (9 / 2 - q) 0 (1 / 2) h0).2.2
    norm_num at hc
  · intro q hq
    have hmul : (q : ℝ) * (2 - Real.sqrt 2 + phi) = 9 * phi := by
      have hd : 2 - Real.sqrt 2 + phi ≠ 0 := ne_of_gt hp1
      field_simp [hd] at hq
      linarith
    have h0 : (((9 - 5 * q) / 2 : ℚ) : ℝ) + ((q : ℚ) : ℝ) * Real.sqrt 2 +
        (((9 - q) / 2 : ℚ) : ℝ) * Real.sqrt 5 = 0 := by
      push_cast; unfold phi at hmul; linarith
    have hres := q_linear_independence_one_sqrt2_sqrt5 ((9 - 5 * q) / 2) q ((9 - q) / 2) h0
    have hq0 : q = 0 := hres.2.1
    have hq9 : (9 - q) / 2 = 0 := hres.2.2
    rw [hq0] at hq9
    norm_num at hq9
  · intro q hq
    have hmul : (q : ℝ) * (2 + phi) = 9 * phi := by
      have hd : 2 + phi ≠ 0 := ne_of_gt hp2
      field_simp [hd] at hq
      linarith
    have h0 : (((9 - 5 * q) / 2 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 2 +
        (((9 - q) / 2 : ℚ) : ℝ) * Real.sqrt 5 = 0 := by
      push_cast; unfold phi at hmul; linarith
    have hres := q_linear_independence_one_sqrt2_sqrt5 ((9 - 5 * q) / 2) 0 ((9 - q) / 2) h0
    have h1 : (9 - 5 * q) / 2 = 0 := hres.1
    have h2' : (9 - q) / 2 = 0 := hres.2.2
    linarith
  · intro q hq
    have hmul : (q : ℝ) * (2 + Real.sqrt 2 + phi) = 9 * phi := by
      have hd : 2 + Real.sqrt 2 + phi ≠ 0 := ne_of_gt hp3
      field_simp [hd] at hq
      linarith
    have h0 : (((9 - 5 * q) / 2 : ℚ) : ℝ) + ((-q : ℚ) : ℝ) * Real.sqrt 2 +
        (((9 - q) / 2 : ℚ) : ℝ) * Real.sqrt 5 = 0 := by
      push_cast; unfold phi at hmul; linarith
    have hres := q_linear_independence_one_sqrt2_sqrt5 ((9 - 5 * q) / 2) (-q) ((9 - q) / 2) h0
    have hq0 : q = 0 := by linarith [hres.2.1]
    have hq9 : (9 - q) / 2 = 0 := hres.2.2
    rw [hq0] at hq9
    norm_num at hq9
  · intro q hq
    have hmul : (q : ℝ) * (4 + phi) = 9 * phi := by
      have hd : 4 + phi ≠ 0 := ne_of_gt hp4
      field_simp [hd] at hq
      linarith
    have h0 : (((9 - 9 * q) / 2 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 2 +
        (((9 - q) / 2 : ℚ) : ℝ) * Real.sqrt 5 = 0 := by
      push_cast; unfold phi at hmul; linarith
    have hres := q_linear_independence_one_sqrt2_sqrt5 ((9 - 9 * q) / 2) 0 ((9 - q) / 2) h0
    have h1 : (9 - 9 * q) / 2 = 0 := hres.1
    have h2' : (9 - q) / 2 = 0 := hres.2.2
    linarith

/-- T14: `L10(w_s, w)` observer clearance window dichotomy:
    `4 + w_s + w < 10 w < 9 w_s + w <-> (4 + w_s)/9 < w < w_s`;
    non-empty iff `w_s > 1/2` (empty at `w_crit`, open around `w = 1` at `w_s = phi`). -/
theorem l10_observer_clearance_window_dichotomy (ws w : ℝ) :
    ((4 + ws + w < 10 * w ∧ 10 * w < 9 * ws + w) ↔ ((4 + ws) / 9 < w ∧ w < ws)) ∧
    ((4 + ws) / 9 < ws ↔ ws > 1 / 2) ∧
    (¬ ((4 + wCrit) / 9 < wCrit)) ∧
    ((4 + phi) / 9 < 2 / 3 ∧ (2 : ℝ) / 3 < 1 ∧ (1 : ℝ) < phi) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2lt : Real.sqrt 2 < 3 / 2 := by nlinarith [h2, Real.sqrt_nonneg 2]
  have h5lt : Real.sqrt 5 < 3 := by nlinarith [h5, Real.sqrt_nonneg 5]
  have h5gt : 2 < Real.sqrt 5 := by nlinarith [h5, Real.sqrt_nonneg 5]
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · constructor <;> intro h <;> linarith
  · unfold wCrit; linarith
  · unfold phi; exact ⟨by linarith, by norm_num, by linarith⟩

/-- T15: Exact apex-to-observer effective resistance law on `L10(w_s, w)`:
    universal sandwich `(1/(9w), 1/w)` plus exact algebraic evaluations at the
    Golden taper `(phi, 1)`, Silver `C26` lock `(2, w_crit)`, and symmetric Silver `(w_crit, w_crit)`. -/
theorem l10_apex_observer_resistance_golden_vs_silver_locks (ws w : ℝ)
    (hws : 0 < ws) (hw : 0 < w) :
    (1 / (9 * w) < rEffL10 ws w ∧ rEffL10 ws w < 1 / w) ∧
    rEffL10 phi 1 = (3 + 4 * Real.sqrt 5) / 71 ∧
    rEffL10 2 wCrit = (47 + 31 * Real.sqrt 2) / 287 ∧
    rEffL10 wCrit wCrit = (Real.sqrt 2 + 1) / 5 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc
      Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [h2]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2gt : 1 < Real.sqrt 2 := by nlinarith [h2, Real.sqrt_nonneg 2]
  have hwc_pos : 0 < wCrit := by unfold wCrit; linarith
  have hphi_pos : 0 < phi := by unfold phi; linarith [Real.sqrt_nonneg 5]
  have hden_gen : 0 < w * (9 * ws + w) := by positivity
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold rEffL10
    rw [div_lt_div_iff₀ (by positivity) hden_gen]
    nlinarith
  · unfold rEffL10
    rw [div_lt_div_iff₀ hden_gen hw]
    nlinarith
  · unfold rEffL10
    have hden1 : 1 * (9 * phi + 1) ≠ 0 := by linarith
    field_simp [hden1]
    unfold phi
    calc
      (1 + (1 + Real.sqrt 5) / 2) * 71
          = (3 + 4 * Real.sqrt 5) * (9 * ((1 + Real.sqrt 5) / 2) + 1) +
              (90 - 18 * Real.sqrt 5 ^ 2) := by ring
      _ = (3 + 4 * Real.sqrt 5) * (9 * ((1 + Real.sqrt 5) / 2) + 1) := by rw [h5]; ring
  · unfold rEffL10
    have hden2 : wCrit * (9 * 2 + wCrit) ≠ 0 := by positivity
    field_simp [hden2]
    unfold wCrit
    calc
      (Real.sqrt 2 - 1 + 2) * 287
          = (47 + 31 * Real.sqrt 2) * ((Real.sqrt 2 - 1) * (9 * 2 + (Real.sqrt 2 - 1))) -
              31 * (Real.sqrt 2 ^ 3 - 2 * Real.sqrt 2) - 543 * (Real.sqrt 2 ^ 2 - 2) := by ring
      _ = (47 + 31 * Real.sqrt 2) * ((Real.sqrt 2 - 1) * (9 * 2 + (Real.sqrt 2 - 1))) := by
          rw [h2_3, h2]; ring
  · unfold rEffL10
    have hden3 : wCrit * (9 * wCrit + wCrit) ≠ 0 := by positivity
    field_simp [hden3]
    unfold wCrit
    calc
      (Real.sqrt 2 - 1 + (Real.sqrt 2 - 1)) * 5
          = (Real.sqrt 2 + 1) * ((Real.sqrt 2 - 1) * (9 * (Real.sqrt 2 - 1) + (Real.sqrt 2 - 1))) -
              10 * (Real.sqrt 2 ^ 3 - 2 * Real.sqrt 2) + 10 * (Real.sqrt 2 ^ 2 - 2) := by ring
      _ = (Real.sqrt 2 + 1) * ((Real.sqrt 2 - 1) * (9 * (Real.sqrt 2 - 1) + (Real.sqrt 2 - 1))) := by
          rw [h2_3, h2]; ring

/-! ### 4. Sector D — Three-Field Disjointness, `p = 5` Non-Ramification & Ledger v66 (T16–T20) -/

/-- T16: Global `p = 5` non-ramification across all six nonlinear irreducible factors
    of `L26` and dual `L(C26*)`: exact discriminants `{8, 148, 564, 81, 169, 24}`,
    every one coprime to `5`. -/
theorem c26_five_nonramification_all_discriminants :
    disc2 1 (-8) 14 = 8 ∧
    disc3 1 (-10) 30 (-26) = 148 ∧
    disc3 1 (-8) 16 (-6) = 564 ∧
    disc3 1 (-9) 24 (-19) = 81 ∧
    disc3 1 (-7) 12 (-5) = 169 ∧
    disc2 1 (-10) 19 = 24 ∧
    (8 : ℤ) % 5 ≠ 0 ∧ (148 : ℤ) % 5 ≠ 0 ∧ (564 : ℤ) % 5 ≠ 0 ∧
    (81 : ℤ) % 5 ≠ 0 ∧ (169 : ℤ) % 5 ≠ 0 ∧ (24 : ℤ) % 5 ≠ 0 := by
  unfold disc2 disc3
  norm_num

/-- T17: Rigorous separation of the `nu_{2,3}(E') ≈ 0.622797` numerical shadow from
    `phi⁻¹ ≈ 0.618034`: `P_{E'}(phi⁻¹) = (21 sqrt 5 - 47)/2 ∈ (-0.03, -0.02)` (strictly
    nonzero), while `P_{E'}(0.622) < 0 < P_{E'}(0.623)` brackets `nu_{2,3}` strictly
    above `phi⁻¹ < 0.619`. -/
theorem c26_chiral_doublet_ne_inv_phi_shadow_gap :
    polyEp phi⁻¹ = (21 * Real.sqrt 5 - 47) / 2 ∧
    polyEp phi⁻¹ ≠ 0 ∧
    (-(3 : ℝ) / 100 < polyEp phi⁻¹ ∧ polyEp phi⁻¹ < -(2 : ℝ) / 100) ∧
    phi⁻¹ < 619 / 1000 ∧
    polyEp (622 / 1000) < 0 ∧
    0 < polyEp (623 / 1000) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hphi_ne : phi ≠ 0 := by unfold phi; linarith
  have hinv : phi⁻¹ = (Real.sqrt 5 - 1) / 2 := by
    field_simp [hphi_ne]
    unfold phi
    nlinarith [h5]
  have hval : polyEp phi⁻¹ = (21 * Real.sqrt 5 - 47) / 2 := by
    rw [hinv]
    unfold polyEp
    calc
      ((Real.sqrt 5 - 1) / 2) ^ 3 - 7 * ((Real.sqrt 5 - 1) / 2) ^ 2 +
          12 * ((Real.sqrt 5 - 1) / 2) - 5
          = (Real.sqrt 5 ^ 2 * Real.sqrt 5 - 17 * Real.sqrt 5 ^ 2 +
              79 * Real.sqrt 5 - 103) / 8 := by ring
      _ = (5 * Real.sqrt 5 - 17 * 5 + 79 * Real.sqrt 5 - 103) / 8 := by rw [h5]
      _ = (21 * Real.sqrt 5 - 47) / 2 := by ring
  have h5_lo : (4694 : ℝ) / 2100 < Real.sqrt 5 := by nlinarith [h5, h5nn]
  have h5_hi : Real.sqrt 5 < (4696 : ℝ) / 2100 := by nlinarith [h5, h5nn]
  have hne : polyEp phi⁻¹ ≠ 0 := by
    rw [hval]
    linarith
  have hinv_lt : phi⁻¹ < 619 / 1000 := by
    rw [hinv]
    have h5_lt : Real.sqrt 5 < 2238 / 1000 := by nlinarith [h5, h5nn]
    linarith
  refine ⟨hval, hne, ⟨by rw [hval]; linarith, by rw [hval]; linarith⟩, hinv_lt, ?_, ?_⟩
  · unfold polyEp; norm_num
  · unfold polyEp; norm_num

/-- T18: Exact polynomial Bézout identities separating the primal Silver quadratic
    `Q_silver(x) = x^2 - 8x + 14` from both the dual magnetic quadratic `Q_dual(x) = x^2 - 10x + 19`
    (unit resultant `+1`) and the polar `A2''` cubic `P_{A2''}(x) = x^3 - 8x^2 + 16x - 6`
    (no shared real roots). -/
theorem c26_primal_silver_dual_magnetic_bezout_unit (x : ℝ) :
    (2 * x - 11) * (x ^ 2 - 10 * x + 19) + (15 - 2 * x) * (x ^ 2 - 8 * x + 14) = 1 ∧
    (x - 5) * (x ^ 3 - 8 * x ^ 2 + 16 * x - 6) + (-x ^ 2 + 5 * x - 2) * (x ^ 2 - 8 * x + 14) = 2 ∧
    ¬ (x ^ 2 - 10 * x + 19 = 0 ∧ x ^ 2 - 8 * x + 14 = 0) ∧
    ¬ (x ^ 3 - 8 * x ^ 2 + 16 * x - 6 = 0 ∧ x ^ 2 - 8 * x + 14 = 0) := by
  have hb1 : (2 * x - 11) * (x ^ 2 - 10 * x + 19) + (15 - 2 * x) * (x ^ 2 - 8 * x + 14) = 1 := by
    ring
  have hb2 : (x - 5) * (x ^ 3 - 8 * x ^ 2 + 16 * x - 6) +
      (-x ^ 2 + 5 * x - 2) * (x ^ 2 - 8 * x + 14) = 2 := by
    ring
  refine ⟨hb1, hb2, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2] at hb1
    norm_num at hb1
  · rintro ⟨h1, h2⟩
    rw [h1, h2] at hb2
    norm_num at hb2

/-- T19: Non-overlapping Wave 12 #1 accounting transition from Ledger v65
    (`651 / 10,571`) to Ledger v66 (`652 / 10,591`), preserving exact tier splits. -/
theorem wave12_mod1_ledger_v66_accounting :
    (68 + 1 = 69) ∧
    (1360 + 20 = 1380) ∧
    (354 + 1 = 355) ∧
    (4636 + 20 = 4656) ∧
    (651 + 1 = 652) ∧
    (10571 + 20 = 10591) ∧
    (355 + 297 = 652) ∧
    (4656 + 5935 = 10591) := by
  norm_num

/-- T20: Master Golden-vs.-Silver hyperbolic synthesis across Sectors A–D. -/
theorem golden_silver_hyperbolic_bridge_master_synthesis :
    matDet (matMetallic (1 : ℝ)) = -1 ∧
    matDet (matMetallic (2 : ℝ)) = -1 ∧
    (3 - Real.sqrt 5) * (3 + Real.sqrt 5) = 4 ∧
    (3 + 2 * Real.sqrt 2) - (4 + Real.sqrt 2) = wCrit ∧
    9 * wCrit < 4 + wCrit ∧
    (∀ q : ℚ, (q : ℝ) ≠ (9 * phi) / (2 - Real.sqrt 2 + phi)) ∧
    rEffL10 phi 1 = (3 + 4 * Real.sqrt 5) / 71 ∧
    polyEp phi⁻¹ ≠ 0 ∧
    (∀ x : ℝ, (2 * x - 11) * (x ^ 2 - 10 * x + 19) + (15 - 2 * x) * (x ^ 2 - 8 * x + 14) = 1) := by
  refine ⟨(metallic_mat_det_trace_and_conjugate_roots 1).1,
    (metallic_mat_det_trace_and_conjugate_roots 2).1,
    golden_k1_c20_spectral_bounds_exact.2.2.2.2.2.2.2,
    (c26_ramanujan_confinement_and_l79_wcrit_headroom 0).1,
    l9_silver_failure_and_rational_collapse.1,
    l9_golden_biquadratic_nontrapping_all_modes.2.2.2.2.2.1,
    (l10_apex_observer_resistance_golden_vs_silver_locks 1 1 (by norm_num) (by norm_num)).2.1,
    c26_chiral_doublet_ne_inv_phi_shadow_gap.2.1,
    fun x => (c26_primal_silver_dual_magnetic_bezout_unit x).1⟩

end

end UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge

#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.metallic_mat_det_trace_and_conjugate_roots
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.metallic_mat_square_and_det_alternation
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.fibonacci_matrix_power_and_cassini_bracket
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.golden_k1_c20_spectral_bounds_exact
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.silver_k2_ramanujan_window_exact
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.c26_octagonal_silver_shift_and_homo_lock
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.c26_ramanujan_confinement_and_l79_wcrit_headroom
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.c26_ihara_graph_rh_discriminant_strict_neg
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.testbed2b_silver_pt_radical_and_quadruple_invariant
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.kepler_triangle_unique_golden_and_axial_clearance
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.l9_silver_failure_and_rational_collapse
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.q_linear_independence_one_sqrt2_sqrt5
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.l9_golden_biquadratic_nontrapping_all_modes
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.l10_observer_clearance_window_dichotomy
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.l10_apex_observer_resistance_golden_vs_silver_locks
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.c26_five_nonramification_all_discriminants
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.c26_chiral_doublet_ne_inv_phi_shadow_gap
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.c26_primal_silver_dual_magnetic_bezout_unit
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.wave12_mod1_ledger_v66_accounting
#print axioms UHFT.CoreAuditNext12.GoldenSilverHyperbolicBridge.golden_silver_hyperbolic_bridge_master_synthesis
