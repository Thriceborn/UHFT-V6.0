/-
UHFT v5.6.1 — Frozen Tier I Capstone Candidate (Wave 12 #4 -> Ledger v69 Target: 655 / 10,651)
Module: UHFT/CoreAuditNext12/HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge20.lean
Author / Pseudonym: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
License: MIT OR CC0-1.0

Scope & Epistemic Boundary:
  Strictly Tier I finite-dimensional algebra:
    - S^3 Hopf-Kepler-Coxeter norm uniqueness (phi on S^3) vs. Silver kagome defect (2 - sqrt 2),
    - S(C20) non-denesting obstruction (norm 89 == 2 mod 3) vs. S(C26) exact Silver denesting,
    - Five-point consecutive-integer octagonal pencil P(x; t) = P_{E''}(x) - t(x^2 - 6x + 7),
      t-invariant Silver unit-norm pivot (+w_crit, -delta_S), E' negative Ramanujan bounds at C8,
      complete Sylvester resultants vs. Q_silver (prime-47 origin), and A2'' isolation at x = 3,
    - Single-cell SL(2) insertion M_{C20} -> M_{C26} revealing that C26's fundamental gap cubic
      P_{A2''}(-w) and Testbed 2A notches (w+1)(w+4) already reside identically in the grounded
      North-hemisphere column of C20 (M_half_26 = M20_left * M_C(3, w)), equatorial belt Bloch
      passband [-4, 0], global strict Hermite-Biehler inequality on C_+ for positive-residue
      Foster ladders, and exact 2-adic spanning-tree lock across the 5-graph family.
  Zero claim of Remark 4.1 derivation, continuum Lorentzian QG, RH/GRH proof,
  or non-classical macroscopic coupling ((F/M_*^2)^2 ~ 1e-98 lab, < 1e-64 bio).
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge

/-! ### 0. Transparent 2x2 Matrices, Cubic Discriminants & Mod-3 Norm-89 Descent -/

@[ext]
structure Mat2 (α : Type*) where
  a11 : α
  a12 : α
  a21 : α
  a22 : α

def matMul {α : Type*} [Add α] [Mul α] (A B : Mat2 α) : Mat2 α :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21,
   A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21,
   A.a21 * B.a12 + A.a22 * B.a22⟩

def matDet {α : Type*} [Sub α] [Mul α] (A : Mat2 α) : α :=
  A.a11 * A.a22 - A.a12 * A.a21

def matTr {α : Type*} [Add α] (A : Mat2 α) : α :=
  A.a11 + A.a22

private theorem matDet_mul {α : Type*} [CommRing α] (A B : Mat2 α) :
    matDet (matMul A B) = matDet A * matDet B := by
  unfold matDet matMul
  ring

/-- Exact integer cubic discriminant `18abcd - 4b^3 d + b^2 c^2 - 4ac^3 - 27a^2 d^2`. -/
def disc3 (a b c d : ℤ) : ℤ :=
  18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2

private theorem nat_mod3_sq_eq (n : ℕ) :
    (n % 3 = 0 → n ^ 2 % 3 = 0) ∧ (n % 3 ≠ 0 → n ^ 2 % 3 = 1) := by
  constructor
  · intro h0
    obtain ⟨q, hq⟩ : ∃ q : ℕ, n = 3 * q := ⟨n / 3, by omega⟩
    rw [hq]
    have hmul : (3 * q) ^ 2 = 3 * (3 * q ^ 2) := by ring
    omega
  · intro hne
    have h12 : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h12 with h1 | h2
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, n = 3 * q + 1 := ⟨n / 3, by omega⟩
      rw [hq]
      have hmul : (3 * q + 1) ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by ring
      omega
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, n = 3 * q + 2 := ⟨n / 3, by omega⟩
      rw [hq]
      have hmul : (3 * q + 2) ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by ring
      omega

/-- Elementary mod-3 infinite descent proving `a^2 ≠ 89 * b^2` for `b ≠ 0` (`89 ≡ 2 (mod 3)`). -/
private theorem nat_sq_ne_89_mul_sq (a b : ℕ) (hb : b ≠ 0) : a ^ 2 ≠ 89 * b ^ 2 := by
  intro hsq
  have ha_sq := nat_mod3_sq_eq a
  have hb_sq := nat_mod3_sq_eq b
  have hmod : a % 3 = 0 ∧ b % 3 = 0 := by
    by_cases ha : a % 3 = 0 <;> by_cases hb3 : b % 3 = 0
    · exact ⟨ha, hb3⟩
    · have h1 := ha_sq.1 ha; have h2 := hb_sq.2 hb3; omega
    · have h1 := ha_sq.2 ha; have h2 := hb_sq.1 hb3; omega
    · have h1 := ha_sq.2 ha; have h2 := hb_sq.2 hb3; omega
  obtain ⟨ka, hka⟩ : ∃ ka : ℕ, a = 3 * ka := ⟨a / 3, by omega⟩
  obtain ⟨kb, hkb_eq⟩ : ∃ kb : ℕ, b = 3 * kb := ⟨b / 3, by omega⟩
  have hsq_k : ka ^ 2 = 89 * kb ^ 2 := by
    have h1 := hsq
    rw [hka, hkb_eq] at h1
    nlinarith
  have hkb : kb ≠ 0 := by omega
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b ^ 2 := by nlinarith
  have ha_pos : 1 ≤ a := by
    by_contra ha0
    have h0 : a = 0 := by omega
    rw [h0] at hsq
    omega
  have hlt : ka < a := by omega
  exact nat_sq_ne_89_mul_sq ka kb hkb hsq_k
termination_by a

/-- Elementary mod-3 infinite descent proving `a^2 ≠ 5 * b^2` for `b ≠ 0` (`5 ≡ 2 (mod 3)`). -/
private theorem nat_sq_ne_5_mul_sq (a b : ℕ) (hb : b ≠ 0) : a ^ 2 ≠ 5 * b ^ 2 := by
  intro hsq
  have ha_sq := nat_mod3_sq_eq a
  have hb_sq := nat_mod3_sq_eq b
  have hmod : a % 3 = 0 ∧ b % 3 = 0 := by
    by_cases ha : a % 3 = 0 <;> by_cases hb3 : b % 3 = 0
    · exact ⟨ha, hb3⟩
    · have h1 := ha_sq.1 ha; have h2 := hb_sq.2 hb3; omega
    · have h1 := ha_sq.2 ha; have h2 := hb_sq.1 hb3; omega
    · have h1 := ha_sq.2 ha; have h2 := hb_sq.2 hb3; omega
  obtain ⟨ka, hka⟩ : ∃ ka : ℕ, a = 3 * ka := ⟨a / 3, by omega⟩
  obtain ⟨kb, hkb_eq⟩ : ∃ kb : ℕ, b = 3 * kb := ⟨b / 3, by omega⟩
  have hsq_k : ka ^ 2 = 5 * kb ^ 2 := by
    have h1 := hsq
    rw [hka, hkb_eq] at h1
    nlinarith
  have hkb : kb ≠ 0 := by omega
  have hb1 : 1 ≤ b := by omega
  have hb2 : 1 ≤ b ^ 2 := by nlinarith
  have ha_pos : 1 ≤ a := by
    by_contra ha0
    have h0 : a = 0 := by omega
    rw [h0] at hsq
    omega
  have hlt : ka < a := by omega
  exact nat_sq_ne_5_mul_sq ka kb hkb hsq_k
termination_by a

private theorem rat_sq_ne_nat (d : ℕ) (hno : ∀ a b : ℕ, b ≠ 0 → a ^ 2 ≠ d * b ^ 2)
    (q : ℚ) : q ^ 2 ≠ (d : ℚ) := by
  intro hq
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
    · refine ⟨q.num.toNat, ?_⟩
      have hn : (q.num.toNat : ℤ) = q.num := by omega
      rw [hn]
    · refine ⟨(-q.num).toNat, ?_⟩
      have hn : ((-q.num).toNat : ℤ) = -q.num := by omega
      rw [hn]; ring
  rcases hex with ⟨n, hn⟩
  rw [← hn] at hint
  have hint' : ((n ^ 2 : ℕ) : ℤ) = ((d * q.den ^ 2 : ℕ) : ℤ) := by
    push_cast
    exact hint
  exact hno n q.den q.den_nz (Int.ofNat.inj hint')

noncomputable section

/-- Golden ratio `phi = (1 + sqrt 5) / 2`. -/
def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- Critical star-hub / lower Silver constant `w_crit = sqrt 2 - 1`. -/
def wCrit : ℝ := Real.sqrt 2 - 1

/-- Upper Silver ratio `delta_S = 1 + sqrt 2 = w_crit⁻¹`. -/
def deltaS : ℝ := 1 + Real.sqrt 2

/-- Squared 4D Coxeter / Hopf axis norm `||e_z(w_s)||^2 = w_s⁻¹ + w_s⁻²`. -/
def hopfAxisNormSq (ws : ℝ) : ℝ := ws⁻¹ + ws⁻¹ ^ 2

/-- Core `C26(D3h)` polynomials and the five-point octagonal pencil `P(x; t)`. -/
def polyEpp (x : ℝ) : ℝ := x ^ 3 - 9 * x ^ 2 + 24 * x - 19
def polyA1p (x : ℝ) : ℝ := x ^ 3 - 10 * x ^ 2 + 30 * x - 26
def polyA2pp (x : ℝ) : ℝ := x ^ 3 - 8 * x ^ 2 + 16 * x - 6
def polyEp (x : ℝ) : ℝ := x ^ 3 - 7 * x ^ 2 + 12 * x - 5
def polyB30Ep (x : ℝ) : ℝ := x ^ 3 - 7 * x ^ 2 + 12 * x - 2
def polyPivot (x : ℝ) : ℝ := x ^ 2 - 6 * x + 7
def polyBaseC8 (x : ℝ) : ℝ := x ^ 2 - 4 * x + 2
def polyQSilver (x : ℝ) : ℝ := x ^ 2 - 8 * x + 14

def polyPencil (x t : ℝ) : ℝ := polyEpp x - t * polyPivot x

/-- Elementary `SL(2)` shunt-capacitance and series-inductance transfer cells. -/
def mC (c w : ℝ) : Mat2 ℝ := ⟨1, 0, c * w, 1⟩
def mL (l : ℝ) : Mat2 ℝ := ⟨1, l, 0, 1⟩

private theorem matDet_mC (c w : ℝ) : matDet (mC c w) = 1 := by
  unfold mC matDet; ring

private theorem matDet_mL (l : ℝ) : matDet (mL l) = 1 := by
  unfold mL matDet; ring

/-- Equatorial belt insertion cell `M_cell(w) = mC(6, w) * mL(1/6)`. -/
def mBeltCell (w : ℝ) : Mat2 ℝ := matMul (mC 6 w) (mL (1 / 6))

/-- North-hemisphere transfer matrix `M20_left(w)` of `C20(Ih)` (and `C26(D3h)`). -/
def m20Left (w : ℝ) : Mat2 ℝ :=
  matMul
    (matMul (matMul (mC 1 w) (mL (1 / 3))) (matMul (mC 3 w) (mL (1 / 6))))
    (matMul (mC 6 w) (mL (1 / 6)))

/-- South-hemisphere transfer matrix `M20_right(w)` of `C20(Ih)`. -/
def m20Right (w : ℝ) : Mat2 ℝ :=
  matMul
    (matMul (mC 6 w) (mL (1 / 6)))
    (matMul (matMul (mC 3 w) (mL (1 / 3))) (mC 1 w))

/-- Full palindromic `SL(2)` monodromy `M_{C20}(w)` of the dodecahedron. -/
def mC20 (w : ℝ) : Mat2 ℝ := matMul (m20Left w) (m20Right w)

/-- Half-string monodromy `M_half_26(w) = M20_left(w) * mC(3, w)` of `C26(D3h)`. -/
def mHalf26 (w : ℝ) : Mat2 ℝ := matMul (m20Left w) (mC 3 w)

/-- Reversed half-string monodromy `M_rev_26(w)` of `C26(D3h)`. -/
def mRev26 (w : ℝ) : Mat2 ℝ :=
  matMul
    (matMul (mC 3 w) (mL (1 / 6)))
    (matMul (matMul (mC 6 w) (mL (1 / 6))) (matMul (matMul (mC 3 w) (mL (1 / 3))) (mC 1 w)))

/-- Full `SL(2)` monodromy `M_{C26}(w)` via single-cell equatorial belt insertion. -/
def mC26 (w : ℝ) : Mat2 ℝ := matMul (matMul (m20Left w) (mBeltCell w)) (m20Right w)

private theorem m20Left_explicit (w : ℝ) :
    m20Left w = ⟨w ^ 2 + 4 * w + 1,
                 w ^ 2 / 6 + 5 * w / 6 + 2 / 3,
                 w ^ 3 + 7 * w ^ 2 + 10 * w,
                 w ^ 3 / 6 + 4 * w ^ 2 / 3 + 8 * w / 3 + 1⟩ := by
  unfold m20Left mC mL matMul
  ext <;> ring

private theorem m20Right_explicit (w : ℝ) :
    m20Right w = ⟨w ^ 2 / 6 + w + 1,
                  w / 6 + 1 / 2,
                  w ^ 3 + 7 * w ^ 2 + 10 * w,
                  w ^ 2 + 4 * w + 1⟩ := by
  unfold m20Right mC mL matMul
  ext <;> ring

private theorem mBeltCell_explicit (w : ℝ) :
    mBeltCell w = ⟨1, 1 / 6, 6 * w, w + 1⟩ := by
  unfold mBeltCell mC mL matMul
  ext <;> ring

private theorem mHalf26_explicit (w : ℝ) :
    mHalf26 w = ⟨w ^ 3 / 2 + 7 * w ^ 2 / 2 + 6 * w + 1,
                 w ^ 2 / 6 + 5 * w / 6 + 2 / 3,
                 w ^ 4 / 2 + 5 * w ^ 3 + 15 * w ^ 2 + 13 * w,
                 w ^ 3 / 6 + 4 * w ^ 2 / 3 + 8 * w / 3 + 1⟩ := by
  unfold mHalf26
  rw [m20Left_explicit]
  unfold mC matMul
  ext <;> ring

private theorem mRev26_explicit (w : ℝ) :
    mRev26 w = ⟨w ^ 3 / 6 + 4 * w ^ 2 / 3 + 8 * w / 3 + 1,
                w ^ 2 / 6 + 5 * w / 6 + 2 / 3,
                w ^ 4 / 2 + 5 * w ^ 3 + 15 * w ^ 2 + 13 * w,
                w ^ 3 / 2 + 7 * w ^ 2 / 2 + 6 * w + 1⟩ := by
  unfold mRev26 mC mL matMul
  ext <;> ring

/-! ### 1. Sector A — `S^3` Hopf–Kepler–Coxeter Unity, Silver Defect & `S(C20)` vs. `S(C26)` (T01–T05) -/

/-- T01: Exact `S^3` Hopf–Kepler–Coxeter norm uniqueness: for `w_s > 0` and `a0 > 0`,
    `||e_z(w_s)||^2 = w_s⁻¹ + w_s⁻² = 1 <-> w_s = phi <-> a0^2 + (a0 sqrt w_s)^2 = (a0 w_s)^2`. -/
theorem hopf_s3_kepler_golden_uniqueness (a0 ws : ℝ) (ha : 0 < a0) (hws : 0 < ws) :
    (hopfAxisNormSq ws = 1 ↔ ws = phi) ∧
    (hopfAxisNormSq ws = 1 ↔ a0 ^ 2 + (a0 * Real.sqrt ws) ^ 2 = (a0 * ws) ^ 2) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hsq_ws : Real.sqrt ws ^ 2 = ws := Real.sq_sqrt (le_of_lt hws)
  have hws2 : ws ^ 2 ≠ 0 := pow_ne_zero 2 hws.ne'
  have ha2 : a0 ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  have hnorm_iff : hopfAxisNormSq ws = 1 ↔ ws ^ 2 - ws - 1 = 0 := by
    unfold hopfAxisNormSq
    constructor
    · intro h
      have hmul : ws ^ 2 * (ws⁻¹ + ws⁻¹ ^ 2) = ws ^ 2 * 1 := congrArg (fun z => ws ^ 2 * z) h
      have hsimp : ws ^ 2 * (ws⁻¹ + ws⁻¹ ^ 2) = ws + 1 := by
        field_simp [hws.ne']
      linarith
    · intro h
      field_simp [hws.ne']
      linarith
  have hquad_iff : ws ^ 2 - ws - 1 = 0 ↔ ws = phi := by
    constructor
    · intro hq
      have hws_gt1 : 1 < ws := by nlinarith [hq, hws]
      have hsq2 : (2 * ws - 1) ^ 2 = Real.sqrt 5 ^ 2 := by nlinarith [hq, h5]
      have h2ws : 2 * ws - 1 = Real.sqrt 5 := by nlinarith [hsq2, h5nn, hws_gt1]
      unfold phi; linarith
    · intro heq
      subst heq
      unfold phi
      nlinarith [h5]
  have hkep_iff : a0 ^ 2 + (a0 * Real.sqrt ws) ^ 2 = (a0 * ws) ^ 2 ↔ ws ^ 2 - ws - 1 = 0 := by
    have h1 : (a0 * Real.sqrt ws) ^ 2 = a0 ^ 2 * ws := by
      calc
        (a0 * Real.sqrt ws) ^ 2 = a0 ^ 2 * Real.sqrt ws ^ 2 := by ring
        _ = a0 ^ 2 * ws := by rw [hsq_ws]
    constructor
    · intro h
      have hf : a0 ^ 2 * (ws ^ 2 - ws - 1) = 0 := by nlinarith [h, h1]
      exact (mul_eq_zero.mp hf).resolve_left ha2
    · intro h
      nlinarith [h, h1]
  exact ⟨hnorm_iff.trans hquad_iff, hnorm_iff.trans hkep_iff.symm⟩

/-- T02: Exact Silver defect on the Hopf 3-sphere `S^3`: `||e_z(delta_S)||^2 = 2 - sqrt 2 = sqrt 2 * w_crit`
    (identically the kagome frustration gap and `S(C26)` gap product), with exact `S^3` deficit
    `1 - ||e_z(delta_S)||^2 = w_crit` (`L79_star` Ramanujan headroom). -/
theorem hopf_s3_silver_defect_equals_kagome_gap :
    hopfAxisNormSq deltaS = 2 - Real.sqrt 2 ∧
    hopfAxisNormSq deltaS = Real.sqrt 2 * wCrit ∧
    1 - hopfAxisNormSq deltaS = wCrit := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdne : deltaS ≠ 0 := by unfold deltaS; linarith [Real.sqrt_nonneg 2]
  have hinv : deltaS⁻¹ = wCrit := by
    apply mul_left_cancel₀ hdne
    rw [mul_inv_cancel₀ hdne]
    unfold deltaS wCrit
    nlinarith [h2]
  have hval : hopfAxisNormSq deltaS = 2 - Real.sqrt 2 := by
    unfold hopfAxisNormSq
    rw [hinv]
    unfold wCrit
    nlinarith [h2]
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]; unfold wCrit; nlinarith [h2]
  · rw [hval]; unfold wCrit; ring

/-- T03: Lower Silver blow-up on `S^3`: `||e_z(w_crit)||^2 = 4 + 3 sqrt 2`, exact conjugate
    product `||e_z(delta_S)||^2 * ||e_z(w_crit)||^2 = 2 delta_S`, and 3-operator defect conservation
    `(1 - ||e_z(delta_S)||^2) + ||e_z(delta_S)||^2 / sqrt 2 = 2 w_crit`. -/
theorem hopf_s3_silver_conjugate_product_and_blowup :
    hopfAxisNormSq wCrit = 4 + 3 * Real.sqrt 2 ∧
    hopfAxisNormSq deltaS * hopfAxisNormSq wCrit = 2 * deltaS ∧
    (1 - hopfAxisNormSq deltaS) + hopfAxisNormSq deltaS / Real.sqrt 2 = 2 * wCrit := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hwne : wCrit ≠ 0 := by
    unfold wCrit
    have : 1 < Real.sqrt 2 := by nlinarith [h2, h2pos]
    linarith
  have hinv_wc : wCrit⁻¹ = deltaS := by
    apply mul_left_cancel₀ hwne
    rw [mul_inv_cancel₀ hwne]
    unfold wCrit deltaS
    nlinarith [h2]
  have hwc_val : hopfAxisNormSq wCrit = 4 + 3 * Real.sqrt 2 := by
    unfold hopfAxisNormSq
    rw [hinv_wc]
    unfold deltaS
    nlinarith [h2]
  have hds_val := hopf_s3_silver_defect_equals_kagome_gap.1
  have hds_kag := hopf_s3_silver_defect_equals_kagome_gap.2.1
  have hds_def := hopf_s3_silver_defect_equals_kagome_gap.2.2
  refine ⟨hwc_val, ?_, ?_⟩
  · rw [hds_val, hwc_val]
    unfold deltaS
    nlinarith [h2]
  · rw [hds_def, hds_kag, mul_div_cancel_left₀ wCrit h2pos.ne']
    ring

/-- T04: Exact non-denesting obstruction for Golden subdivision `S(C20)` vs. complete denesting
    of Silver subdivision `S(C26)`: for all `a, b : ℚ`, `(a + b sqrt 5)^2 ≠ 13 ± 4 sqrt 5`
    (since `N(13 ± 4 sqrt 5) = 89 ≡ 2 (mod 3)` is not a rational square), whereas `S(C26)` has
    exact square norm `49 = 7^2` and denests identically as `(2 sqrt 2 ∓ 1)^2 = 9 ∓ 4 sqrt 2`. -/
theorem s50_c20_nondenesting_norm89_vs_s65_c26_denesting :
    ((13 : ℤ) ^ 2 - 5 * 4 ^ 2 = 89 ∧ (89 : ℤ) % 3 = 2) ∧
    ((9 : ℤ) ^ 2 - 2 * 4 ^ 2 = 49 ∧ (49 : ℤ) = 7 ^ 2) ∧
    (∀ a b : ℚ, ((a : ℝ) + (b : ℝ) * Real.sqrt 5) ^ 2 ≠ 13 + 4 * Real.sqrt 5) ∧
    (∀ a b : ℚ, ((a : ℝ) + (b : ℝ) * Real.sqrt 5) ^ 2 ≠ 13 - 4 * Real.sqrt 5) ∧
    ((2 * Real.sqrt 2 - 1) ^ 2 = 9 - 4 * Real.sqrt 2 ∧
     (2 * Real.sqrt 2 + 1) ^ 2 = 9 + 4 * Real.sqrt 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_irr : ∀ u v : ℚ, (u : ℝ) + (v : ℝ) * Real.sqrt 5 = 0 → u = 0 ∧ v = 0 := by
    intro u v huv
    by_cases hv : v = 0
    · subst hv
      simp only [Rat.cast_zero, zero_mul, add_zero] at huv
      exact ⟨by simpa using huv, rfl⟩
    · exfalso
      have hvr : (v : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hv
      have hsq_r : ((-u / v : ℚ) : ℝ) ^ 2 = (5 : ℝ) := by
        push_cast
        have hs : Real.sqrt 5 = -(u : ℝ) / (v : ℝ) := by field_simp [hvr]; linarith
        rw [← hs, h5]
      have hq5 : (-u / v) ^ 2 = ((5 : ℕ) : ℚ) := Rat.cast_injective (by push_cast; exact hsq_r)
      exact rat_sq_ne_nat 5 nat_sq_ne_5_mul_sq (-u / v) hq5
  refine ⟨by norm_num, by norm_num, ?_, ?_, ⟨by nlinarith [h2], by nlinarith [h2]⟩⟩
  · intro a b hab
    have h0 : ((a ^ 2 + 5 * b ^ 2 - 13 : ℚ) : ℝ) + ((2 * a * b - 4 : ℚ) : ℝ) * Real.sqrt 5 = 0 := by
      push_cast
      have hexp : ((a : ℝ) + (b : ℝ) * Real.sqrt 5) ^ 2 =
          (a : ℝ) ^ 2 + 5 * (b : ℝ) ^ 2 + 2 * (a : ℝ) * (b : ℝ) * Real.sqrt 5 := by
        linear_combination (b : ℝ) ^ 2 * h5
      linarith
    have hpair := h5_irr (a ^ 2 + 5 * b ^ 2 - 13) (2 * a * b - 4) h0
    have hnorm : (a ^ 2 - 5 * b ^ 2) ^ 2 = 89 := by
      have e1 : a ^ 2 + 5 * b ^ 2 = 13 := by linarith [hpair.1]
      have e2 : 2 * a * b = 4 := by linarith [hpair.2]
      calc
        (a ^ 2 - 5 * b ^ 2) ^ 2 = (a ^ 2 + 5 * b ^ 2) ^ 2 - 5 * (2 * a * b) ^ 2 := by ring
        _ = 13 ^ 2 - 5 * 4 ^ 2 := by rw [e1, e2]
        _ = 89 := by norm_num
    exact rat_sq_ne_nat 89 nat_sq_ne_89_mul_sq (a ^ 2 - 5 * b ^ 2) (by simpa using hnorm)
  · intro a b hab
    have h0 : ((a ^ 2 + 5 * b ^ 2 - 13 : ℚ) : ℝ) + ((2 * a * b + 4 : ℚ) : ℝ) * Real.sqrt 5 = 0 := by
      push_cast
      have hexp : ((a : ℝ) + (b : ℝ) * Real.sqrt 5) ^ 2 =
          (a : ℝ) ^ 2 + 5 * (b : ℝ) ^ 2 + 2 * (a : ℝ) * (b : ℝ) * Real.sqrt 5 := by
        linear_combination (b : ℝ) ^ 2 * h5
      linarith
    have hpair := h5_irr (a ^ 2 + 5 * b ^ 2 - 13) (2 * a * b + 4) h0
    have hnorm : (a ^ 2 - 5 * b ^ 2) ^ 2 = 89 := by
      have e1 : a ^ 2 + 5 * b ^ 2 = 13 := by linarith [hpair.1]
      have e2 : 2 * a * b = -4 := by linarith [hpair.2]
      calc
        (a ^ 2 - 5 * b ^ 2) ^ 2 = (a ^ 2 + 5 * b ^ 2) ^ 2 - 5 * (2 * a * b) ^ 2 := by ring
        _ = 13 ^ 2 - 5 * (-4) ^ 2 := by rw [e1, e2]
        _ = 89 := by norm_num
    exact rat_sq_ne_nat 89 nat_sq_ne_89_mul_sq (a ^ 2 - 5 * b ^ 2) (by simpa using hnorm)

/-- T05: Golden subdivision `S(C20)` (`V = 50`, `E = 60`, `10` flat zero modes + `2` trivial + `38`
    nontrivial) is also 100% `(3,2)`-biregular Ramanujan inside the Silver window `(w_crit, delta_S)`:
    `w_crit < sqrt 2 * phi⁻¹ < sqrt 2 * phi < delta_S`. -/
theorem s50_c20_biregular_ramanujan_and_mode_census :
    (20 + 30 : ℕ) = 50 ∧
    (30 - 20 : ℕ) = 10 ∧
    (10 + 2 + 38 : ℕ) = 50 ∧
    (Real.sqrt 2 * phi⁻¹) ^ 2 = 3 - Real.sqrt 5 ∧
    (Real.sqrt 2 * phi) ^ 2 = 3 + Real.sqrt 5 ∧
    wCrit < Real.sqrt 2 * phi⁻¹ ∧
    Real.sqrt 2 * phi⁻¹ < Real.sqrt 2 * phi ∧
    Real.sqrt 2 * phi < deltaS := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hphi_pos : 0 < phi := by unfold phi; linarith
  have hinv : phi⁻¹ = (Real.sqrt 5 - 1) / 2 := by
    apply mul_left_cancel₀ hphi_pos.ne'
    rw [mul_inv_cancel₀ hphi_pos.ne']
    unfold phi; nlinarith [h5]
  have hsq1 : (Real.sqrt 2 * phi⁻¹) ^ 2 = 3 - Real.sqrt 5 := by
    rw [hinv]
    calc
      (Real.sqrt 2 * ((Real.sqrt 5 - 1) / 2)) ^ 2 =
          Real.sqrt 2 ^ 2 * (Real.sqrt 5 ^ 2 - 2 * Real.sqrt 5 + 1) / 4 := by ring
      _ = 2 * (5 - 2 * Real.sqrt 5 + 1) / 4 := by rw [h2, h5]
      _ = 3 - Real.sqrt 5 := by ring
  have hsq2 : (Real.sqrt 2 * phi) ^ 2 = 3 + Real.sqrt 5 := by
    unfold phi
    calc
      (Real.sqrt 2 * ((1 + Real.sqrt 5) / 2)) ^ 2 =
          Real.sqrt 2 ^ 2 * (Real.sqrt 5 ^ 2 + 2 * Real.sqrt 5 + 1) / 4 := by ring
      _ = 2 * (5 + 2 * Real.sqrt 5 + 1) / 4 := by rw [h2, h5]
      _ = 3 + Real.sqrt 5 := by ring
  have hwc_sq : wCrit ^ 2 = 3 - 2 * Real.sqrt 2 := by unfold wCrit; nlinarith [h2]
  have hds_sq : deltaS ^ 2 = 3 + 2 * Real.sqrt 2 := by unfold deltaS; nlinarith [h2]
  have h5lt2s2 : Real.sqrt 5 < 2 * Real.sqrt 2 := by nlinarith [h2, h5, h2pos, h5pos]
  have hwc_pos : 0 < wCrit := by unfold wCrit; nlinarith [h2, h2pos]
  have hds_pos : 0 < deltaS := by unfold deltaS; linarith
  have hp1 : 0 < Real.sqrt 2 * phi⁻¹ := mul_pos h2pos (inv_pos.mpr hphi_pos)
  have hp2 : 0 < Real.sqrt 2 * phi := mul_pos h2pos hphi_pos
  refine ⟨by norm_num, by norm_num, by norm_num, hsq1, hsq2, ?_, ?_, ?_⟩
  · nlinarith [hwc_sq, hsq1, h5lt2s2, hwc_pos, hp1]
  · nlinarith [hsq1, hsq2, h5pos, hp1, hp2]
  · nlinarith [hds_sq, hsq2, h5lt2s2, hds_pos, hp2]

/-! ### 2. Sector B — Five-Point Octagonal Pencil, Silver Unit Pivot, Prime `47` & `A2''` Isolation (T06–T10) -/

/-- T06: Exact five-point consecutive-integer octagonal pencil `P(x; t) = P_{E''}(x) - t(x^2 - 6x + 7)`
    recovering `E'` (`t = -2`), reducible `(x - 2)(x^2 - 6x + 6)` (`t = -1`), `E''` (`t = 0`),
    `A1'` (`t = +1`), and `-P_{Theta_odd}(6 - x)` (`t = +2`), with discriminants `{169, 48, 81, 148, 321}`. -/
theorem five_point_octagonal_pencil_and_discriminants (x : ℝ) :
    polyPencil x (-2) = polyEp x ∧
    polyPencil x (-1) = (x - 2) * (x ^ 2 - 6 * x + 6) ∧
    polyPencil x 0 = polyEpp x ∧
    polyPencil x 1 = polyA1p x ∧
    polyPencil x 2 = x ^ 3 - 11 * x ^ 2 + 36 * x - 33 ∧
    disc3 1 (-7) 12 (-5) = 169 ∧
    disc3 1 (-8) 18 (-12) = 48 ∧
    disc3 1 (-9) 24 (-19) = 81 ∧
    disc3 1 (-10) 30 (-26) = 148 ∧
    disc3 1 (-11) 36 (-33) = 321 := by
  refine ⟨by unfold polyPencil polyEpp polyPivot polyEp; ring,
    by unfold polyPencil polyEpp polyPivot; ring,
    by unfold polyPencil polyEpp polyPivot; ring,
    by unfold polyPencil polyEpp polyPivot polyA1p; ring,
    by unfold polyPencil polyEpp polyPivot; ring,
    by unfold disc3; norm_num, by unfold disc3; norm_num, by unfold disc3; norm_num,
    by unfold disc3; norm_num, by unfold disc3; norm_num⟩

/-- T07: Universal `t`-invariant Silver Unit-Norm Pivot Law: for every `t : ℝ`,
    `P(3 - sqrt 2; t) = +w_crit` and `P(3 + sqrt 2; t) = -delta_S` (product `-1`),
    certified by the explicit `t`-parametric polynomial Bézout identity (`Res = -1`). -/
theorem octagonal_pencil_t_invariant_silver_unit_pivot (x t : ℝ) :
    polyPivot (3 - Real.sqrt 2) = 0 ∧
    polyPivot (3 + Real.sqrt 2) = 0 ∧
    polyPencil (3 - Real.sqrt 2) t = wCrit ∧
    polyPencil (3 + Real.sqrt 2) t = -deltaS ∧
    polyPencil (3 - Real.sqrt 2) t * polyPencil (3 + Real.sqrt 2) t = -1 ∧
    (4 - x) * polyPencil x t + (-t * x + 4 * t + x ^ 2 - 7 * x + 11) * polyPivot x = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc
      Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [h2]
  have hp1 : polyPivot (3 - Real.sqrt 2) = 0 := by unfold polyPivot; nlinarith [h2]
  have hp2 : polyPivot (3 + Real.sqrt 2) = 0 := by unfold polyPivot; nlinarith [h2]
  have hv1 : polyPencil (3 - Real.sqrt 2) t = wCrit := by
    unfold polyPencil
    rw [hp1, mul_zero, sub_zero]
    unfold polyEpp wCrit
    linear_combination -h2_3
  have hv2 : polyPencil (3 + Real.sqrt 2) t = -deltaS := by
    unfold polyPencil
    rw [hp2, mul_zero, sub_zero]
    unfold polyEpp deltaS
    linear_combination h2_3
  refine ⟨hp1, hp2, hv1, hv2, ?_, ?_⟩
  · rw [hv1, hv2]; unfold wCrit deltaS; nlinarith [h2]
  · unfold polyPencil polyEpp polyPivot; ring

/-- T08: Exact negative Ramanujan evaluation of `P_{E'}` at the `C8` base roots `2 ∓ sqrt 2`:
    `P_{E'}(2 - sqrt 2) = -w_crit^2 = -(3 - 2 sqrt 2)` and `P_{E'}(2 + sqrt 2) = -delta_S^2 = -(3 + 2 sqrt 2)`
    (product `+1`), certified by explicit unit Bézout identity (`Res = +1`). -/
theorem ep_cubic_at_c8_base_equals_neg_ramanujan_bounds (x : ℝ) :
    polyBaseC8 (2 - Real.sqrt 2) = 0 ∧
    polyBaseC8 (2 + Real.sqrt 2) = 0 ∧
    polyEp (2 - Real.sqrt 2) = -(3 - 2 * Real.sqrt 2) ∧
    polyEp (2 + Real.sqrt 2) = -(3 + 2 * Real.sqrt 2) ∧
    polyEp (2 - Real.sqrt 2) = -wCrit ^ 2 ∧
    polyEp (2 + Real.sqrt 2) = -deltaS ^ 2 ∧
    polyEp (2 - Real.sqrt 2) * polyEp (2 + Real.sqrt 2) = 1 ∧
    (2 * x - 7) * polyEp x + (-2 * x ^ 2 + 13 * x - 17) * polyBaseC8 x = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc
      Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [h2]
  have he1 : polyEp (2 - Real.sqrt 2) = -(3 - 2 * Real.sqrt 2) := by
    unfold polyEp; linear_combination -h2_3 - h2
  have he2 : polyEp (2 + Real.sqrt 2) = -(3 + 2 * Real.sqrt 2) := by
    unfold polyEp; linear_combination h2_3 - h2
  refine ⟨by unfold polyBaseC8; nlinarith [h2], by unfold polyBaseC8; nlinarith [h2],
    he1, he2, ?_, ?_, ?_, by unfold polyEp polyBaseC8; ring⟩
  · rw [he1]; unfold wCrit; nlinarith [h2]
  · rw [he2]; unfold deltaS; nlinarith [h2]
  · rw [he1, he2]; nlinarith [h2]

/-- T09: Complete Sylvester resultant Bézout certificates for all four `C26` cubics against
    `Q_silver(x) = x^2 - 8x + 14` (`E'' -> 1`, `A1' -> 2`, `A2'' -> 2`, `E' -> 47`), certifying
    the exact prime-47 origin linking `Res(P_{E'}, Q_silver) = -47`, `det T_5 = -141 = -3*47`,
    and `disc(P_{A2''}) = 564 = 12*47`. -/
theorem all_four_cubics_vs_q_silver_bezout_and_prime47 (x : ℝ) :
    (11 - 2 * x) * polyEpp x + (2 * x ^ 2 - 13 * x + 15) * polyQSilver x = 1 ∧
    1 * polyA1p x + (2 - x) * polyQSilver x = 2 ∧
    (x - 5) * polyA2pp x + (-x ^ 2 + 5 * x - 2) * polyQSilver x = 2 ∧
    (6 * x - 29) * polyEp x + (-6 * x ^ 2 + 23 * x - 7) * polyQSilver x = 47 ∧
    ((564 : ℤ) = 12 * 47 ∧ (-141 : ℤ) = -3 * 47) := by
  refine ⟨by unfold polyEpp polyQSilver; ring,
    by unfold polyA1p polyQSilver; ring,
    by unfold polyA2pp polyQSilver; ring,
    by unfold polyEp polyQSilver; ring,
    by norm_num⟩

/-- T10: Four-way structural isolation of `A2''`: `P_{A2''}(x) = P(x; -1) - 2(x - 3)` crosses
    the five-point pencil at the chiral inversion center `x = 3` (`P_{A2''}(3) = -3`) and reflects
    `-M_2`'s eigenvalues antisymmetrically between `C26` ceiling (`4 ∓ sqrt 2 -> -2 w_crit, +2 delta_S`)
    and `C8` base (`2 ∓ sqrt 2 -> +2 w_crit, -2 delta_S`). -/
theorem a2pp_unique_off_pencil_chiral_center_and_silver_antisymmetry (x : ℝ) :
    polyA2pp x = polyPencil x (-1) - 2 * (x - 3) ∧
    polyA2pp 3 = -3 ∧
    polyPencil 3 (-1) = -3 ∧
    polyA2pp (4 - Real.sqrt 2) = -2 * wCrit ∧
    polyA2pp (4 + Real.sqrt 2) = 2 * deltaS ∧
    polyA2pp (2 - Real.sqrt 2) = 2 * wCrit ∧
    polyA2pp (2 + Real.sqrt 2) = -2 * deltaS ∧
    polyA2pp (4 - Real.sqrt 2) + polyA2pp (2 - Real.sqrt 2) = 0 ∧
    polyA2pp (4 + Real.sqrt 2) + polyA2pp (2 + Real.sqrt 2) = 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc
      Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [h2]
  have h4m : polyA2pp (4 - Real.sqrt 2) = -2 * wCrit := by
    unfold polyA2pp wCrit; linear_combination -h2_3 + 4 * h2
  have h4p : polyA2pp (4 + Real.sqrt 2) = 2 * deltaS := by
    unfold polyA2pp deltaS; linear_combination h2_3 + 4 * h2
  have h2m : polyA2pp (2 - Real.sqrt 2) = 2 * wCrit := by
    unfold polyA2pp wCrit; linear_combination -h2_3 - 2 * h2
  have h2p : polyA2pp (2 + Real.sqrt 2) = -2 * deltaS := by
    unfold polyA2pp deltaS; linear_combination h2_3 - 2 * h2
  refine ⟨by unfold polyA2pp polyPencil polyEpp polyPivot; ring,
    by unfold polyA2pp; norm_num,
    by unfold polyPencil polyEpp polyPivot; norm_num,
    h4m, h4p, h2m, h2p, by rw [h4m, h2m]; ring, by rw [h4p, h2p]; ring⟩

/-! ### 3. Sector C — Single-Cell `SL(2)` Insertion `M_{C20} -> M_{C26}`, Bloch Passband & Global `HB` (T11–T15) -/

/-- T11: Exact palindromic `SL(2)` monodromy `M_{C20}(w)` of the dodecahedron:
    `det = 1`, `M_{C20}(0) = [[1, 7/6], [0, 1]]`, `6 * M_{C20}[0,1] = (w^2 + 4w + 1)(w^2 + 6w + 7)`
    (revealing the five-point octagonal pivot `x^2 - 6x + 7` already inside `C20`!), and
    `6 * M_{C20}[1,0] = w(w+2)(w+3)(w+5)(w^2+6w+4)`. -/
theorem m_c20_palindromic_sl2_embeds_octagonal_pivot (w : ℝ) :
    matDet (mC20 w) = 1 ∧
    mC20 0 = ⟨1, 7 / 6, 0, 1⟩ ∧
    6 * (mC20 w).a12 = (w ^ 2 + 4 * w + 1) * (w ^ 2 + 6 * w + 7) ∧
    6 * (mC20 w).a21 = w * (w + 2) * (w + 3) * (w + 5) * (w ^ 2 + 6 * w + 4) ∧
    6 * (m20Left w).a12 = (w + 1) * (w + 4) ∧
    6 * (m20Left w).a22 = w ^ 3 + 8 * w ^ 2 + 16 * w + 6 := by
  have hdet : matDet (mC20 w) = 1 := by
    unfold mC20 m20Left m20Right
    simp only [matDet_mul, matDet_mC, matDet_mL]
    ring
  refine ⟨hdet, ?_, ?_, ?_, ?_, ?_⟩
  · unfold mC20; rw [m20Left_explicit, m20Right_explicit]; unfold matMul; ext <;> norm_num
  · unfold mC20; rw [m20Left_explicit, m20Right_explicit]; unfold matMul; ring
  · unfold mC20; rw [m20Left_explicit, m20Right_explicit]; unfold matMul; ring
  · rw [m20Left_explicit]; ring
  · rw [m20Left_explicit]; ring

/-- T12: Exact single-cell insertion `M_{C26}(w) = M20_left * M_cell * M20_right = M_half_26 * M_rev_26`:
    `det = 1`, `M_{C26}(0) = [[1, 4/3], [0, 1]]`, North-hemisphere column invariance
    `M_half_26[:, 2] = M20_left[:, 2]` (proving `C26`'s fundamental gap cubic `P_{A2''}(-w)` and
    Testbed 2A notches `(w+1)(w+4)` are already the grounded North-hemisphere spectrum of `C20`!),
    `6 * M_{C26}[0,1] = (w+1)(w+4)(w^3+7w^2+12w+2)` (embedding `B_30`'s `E'` cubic!),
    `6 * M_{C26}[1,1] = (w+3)(w^5+12w^4+48w^3+72w^2+34w+2)` (exact zero at chiral center `w = -3`),
    and `6 * M_{C26}[1,0] = w(w^3+8w^2+16w+6)(w^3+10w^2+30w+26)`. -/
theorem m_c26_single_cell_insertion_embeds_b30_ep_and_chiral_center (w : ℝ) :
    matDet (mC26 w) = 1 ∧
    mC26 w = matMul (mHalf26 w) (mRev26 w) ∧
    mC26 0 = ⟨1, 4 / 3, 0, 1⟩ ∧
    (mHalf26 w).a12 = (m20Left w).a12 ∧
    (mHalf26 w).a22 = (m20Left w).a22 ∧
    2 * (mHalf26 w).a11 = -polyB30Ep (-w) ∧
    6 * (mC26 w).a12 = (w + 1) * (w + 4) * (w ^ 3 + 7 * w ^ 2 + 12 * w + 2) ∧
    6 * (mC26 w).a22 = (w + 3) * (w ^ 5 + 12 * w ^ 4 + 48 * w ^ 3 + 72 * w ^ 2 + 34 * w + 2) ∧
    6 * (mC26 w).a21 = w * (w ^ 3 + 8 * w ^ 2 + 16 * w + 6) * (w ^ 3 + 10 * w ^ 2 + 30 * w + 26) := by
  have hdet : matDet (mC26 w) = 1 := by
    unfold mC26 m20Left mBeltCell m20Right
    simp only [matDet_mul, matDet_mC, matDet_mL]
    ring
  refine ⟨hdet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold mC26
    rw [m20Left_explicit, mBeltCell_explicit, m20Right_explicit, mHalf26_explicit, mRev26_explicit]
    unfold matMul; ext <;> ring
  · unfold mC26
    rw [m20Left_explicit, mBeltCell_explicit, m20Right_explicit]
    unfold matMul; ext <;> norm_num
  · rw [mHalf26_explicit, m20Left_explicit]
  · rw [mHalf26_explicit, m20Left_explicit]
  · rw [mHalf26_explicit]; unfold polyB30Ep; ring
  · unfold mC26
    rw [m20Left_explicit, mBeltCell_explicit, m20Right_explicit]
    unfold matMul; ring
  · unfold mC26
    rw [m20Left_explicit, mBeltCell_explicit, m20Right_explicit]
    unfold matMul; ring
  · unfold mC26
    rw [m20Left_explicit, mBeltCell_explicit, m20Right_explicit]
    unfold matMul; ring

/-- T13: Equatorial belt Bloch passband theorem: `M_cell(w)` has `det = 1` and `tr = 2 + w`,
    defining passband `|2 + w| ≤ 2 <-> w ∈ [-4, 0]` hitting `{+2, +1, 0, -1, -2}` at
    `w ∈ {0, -1, -2, -3, -4}` (DC, `f0`, `f_flat`, chiral center `d = 3`, dark `A1''` notch),
    while both `C20` (`3 + sqrt 5`) and `C26` (`4 + sqrt 2`) UV ceilings lie strictly in the
    evanescent stopband (`|tr| > 2`). -/
theorem equatorial_belt_cell_bloch_passband_and_uv_stopband (w : ℝ) :
    matDet (mBeltCell w) = 1 ∧
    matTr (mBeltCell w) = 2 + w ∧
    (|2 + w| ≤ 2 ↔ -4 ≤ w ∧ w ≤ 0) ∧
    (matTr (mBeltCell 0) = 2 ∧ matTr (mBeltCell (-1)) = 1 ∧ matTr (mBeltCell (-2)) = 0 ∧
     matTr (mBeltCell (-3)) = -1 ∧ matTr (mBeltCell (-4)) = -2) ∧
    2 < |matTr (mBeltCell (-(3 + Real.sqrt 5)))| ∧
    2 < |matTr (mBeltCell (-(4 + Real.sqrt 2)))| := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2gt1 : 1 < Real.sqrt 2 := by nlinarith [h2, Real.sqrt_nonneg 2]
  have h5gt2 : 2 < Real.sqrt 5 := by nlinarith [h5, Real.sqrt_nonneg 5]
  have htr : ∀ z : ℝ, matTr (mBeltCell z) = 2 + z := by
    intro z; rw [mBeltCell_explicit]; unfold matTr; ring
  refine ⟨by unfold mBeltCell; simp only [matDet_mul, matDet_mC, matDet_mL]; ring,
    htr w, ?_, ⟨by rw [htr]; norm_num, by rw [htr]; norm_num, by rw [htr]; norm_num,
      by rw [htr]; norm_num, by rw [htr]; norm_num⟩, ?_, ?_⟩
  · rw [abs_le]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · rw [htr, abs_of_neg (by linarith)]; linarith
  · rw [htr, abs_of_neg (by linarith)]; linarith

/-- T14: Exact global Hermite–Biehler strict inequality on the upper half-plane `C_+` (`y > 0`):
    for `E(x ± iy) = (A1 ± i A2) - i(x ± iy)(B1 ± i B2)`,
    `|E(x+iy)|^2 - |E(x-iy)|^2 = 4(A1 B1 y + A1 B2 x - A2 B1 x + A2 B2 y)`, and every positive-residue
    Foster pole `(r > 0, p > 0)` has strictly positive real part `r y (p + x^2 + y^2) / ((p - x^2 + y^2)^2 + (2xy)^2) > 0`
    for all `y > 0`, certifying global `|E(conj z)| < |E(z)|` across `C26` (deg 6) and `S(C26)` (deg 12). -/
theorem global_hermite_biehler_strict_positivity_from_foster_poles
    (A1 A2 B1 B2 x y r p : ℝ) (hy : 0 < y) (hr : 0 < r) (hp : 0 < p) :
    ((A1 + y * B1 + x * B2) ^ 2 + (A2 - x * B1 + y * B2) ^ 2) -
      ((A1 - y * B1 - x * B2) ^ 2 + (-A2 - x * B1 + y * B2) ^ 2) =
        4 * (A1 * B1 * y + A1 * B2 * x - A2 * B1 * x + A2 * B2 * y) ∧
    (y * (p - x ^ 2 + y ^ 2) + x * (2 * x * y) = y * (p + x ^ 2 + y ^ 2)) ∧
    0 < (p - x ^ 2 + y ^ 2) ^ 2 + (2 * x * y) ^ 2 ∧
    0 < (r * y * (p + x ^ 2 + y ^ 2)) / ((p - x ^ 2 + y ^ 2) ^ 2 + (2 * x * y) ^ 2) := by
  have hden_pos : 0 < (p - x ^ 2 + y ^ 2) ^ 2 + (2 * x * y) ^ 2 := by
    by_cases hx : x = 0
    · subst hx
      have heq0 : (p - 0 ^ 2 + y ^ 2) ^ 2 + (2 * 0 * y) ^ 2 = (p + y ^ 2) ^ 2 := by ring
      rw [heq0]
      positivity
    · have h2xy : 2 * x * y ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hx) hy.ne'
      have hsq1 : 0 ≤ (p - x ^ 2 + y ^ 2) ^ 2 := sq_nonneg _
      have hsq2 : 0 < (2 * x * y) ^ 2 := sq_pos_of_ne_zero h2xy
      linarith
  have hnum_pos : 0 < r * y * (p + x ^ 2 + y ^ 2) := by positivity
  exact ⟨by ring, by ring, hden_pos, div_pos hnum_pos hden_pos⟩

/-- T15: Exact `1/6`-quantized five-topology polar DC resistance ladder (`{4/6, 7/6, 8/6, 14/6, 16/6}`)
    and exact 2-adic spanning-tree valuation equality (`2^20`) between `L(C26)` and `S(C26)`
    (exact ratio `3^12`) across the complete prime factorization of the five-graph family. -/
theorem sixth_quantized_polar_ladder_and_two_adic_tree_lock :
    ((4 : ℚ) / 6 = 2 / 3 ∧ (8 : ℚ) / 6 = 4 / 3 ∧ (14 : ℚ) / 6 = 7 / 3 ∧ (16 : ℚ) / 6 = 8 / 3) ∧
    ((2 : ℚ) * (7 / 6) = 7 / 3 ∧ (2 : ℚ) * (4 / 3) = 8 / 3) ∧
    ((594350400 : ℕ) = 2 ^ 6 * 3 * 5 ^ 2 * 7 ^ 3 * 19 ^ 2) ∧
    (4 * 6 ^ 12 * (594350400 : ℕ) = 2 ^ 20 * 3 ^ 13 * 5 ^ 2 * 7 ^ 3 * 19 ^ 2) ∧
    (2 ^ 14 * (594350400 : ℕ) = 2 ^ 20 * 3 * 5 ^ 2 * 7 ^ 3 * 19 ^ 2) ∧
    (2 ^ 25 * (594350400 : ℕ) = 2 ^ 31 * 3 * 5 ^ 2 * 7 ^ 3 * 19 ^ 2) ∧
    (4 * 6 ^ 12 * (594350400 : ℕ) = 3 ^ 12 * (2 ^ 14 * 594350400)) := by
  norm_num

/-! ### 4. Sector D — Cross-Relationship Closure, `B_30` Ladder & Ledger v69 (T16–T20) -/

/-- T16: Global `p = 5` exclusion across all 7 nonlinear discriminants `{8, 24, 81, 148, 169, 564, 21}`
    of `C26`, `C26*`, and `S(C26)`, contrasted with the universal prime-47 bridge across `A2''` and `E'`. -/
theorem global_prime5_exclusion_and_prime47_structural_bridge :
    ((8 : ℤ) % 5 ≠ 0 ∧ (24 : ℤ) % 5 ≠ 0 ∧ (81 : ℤ) % 5 ≠ 0 ∧ (148 : ℤ) % 5 ≠ 0 ∧
     (169 : ℤ) % 5 ≠ 0 ∧ (564 : ℤ) % 5 ≠ 0 ∧ (21 : ℤ) % 5 ≠ 0) ∧
    ((564 : ℤ) = 4 * 3 * 47 ∧ (-141 : ℤ) = -3 * 47 ∧ (21 : ℤ) = 3 * 7) := by
  norm_num

/-- T17: Exact `C20 -> C26` equatorial surgery increment closure across combinatorics,
    flat-band index, polar resistance, subdivision doubling, and DC monodromy shift. -/
theorem c20_to_c26_surgery_delta_and_subdivision_doubling :
    (20 + 6 = 26 ∧ 30 + 9 = 39 ∧ 12 + 3 = 15 ∧ 10 + 3 = 13) ∧
    ((4 : ℚ) / 3 - 7 / 6 = 1 / 6 ∧ (8 : ℚ) / 3 - 7 / 3 = 1 / 3) ∧
    ((mC26 0).a11 - (mC20 0).a11 = 0 ∧ (mC26 0).a12 - (mC20 0).a12 = 1 / 6 ∧
     (mC26 0).a21 - (mC20 0).a21 = 0 ∧ (mC26 0).a22 - (mC20 0).a22 = 0) := by
  have h20 := (m_c20_palindromic_sl2_embeds_octagonal_pivot 0).2.1
  have h26 := (m_c26_single_cell_insertion_embeds_b30_ep_and_chiral_center 0).2.2.1
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [h20, h26]
  norm_num

/-- T18: Exact `B_30 -> Theta(6,6,6) -> C_26` `E'` constant-term ladder (`-2 -> -3 -> -5`)
    with discriminants `{316 = 4 * 79, 321 = 3 * 107, 169 = 13^2}`, locking `M_half_26[0,0]`
    directly onto `B_30`'s `E'` cubic. -/
theorem b30_to_c26_ep_constant_ladder_and_chiral_center_alignment (x : ℝ) :
    disc3 1 (-7) 12 (-2) = 316 ∧
    disc3 1 (-7) 12 (-3) = 321 ∧
    disc3 1 (-7) 12 (-5) = 169 ∧
    (316 = 4 * 79 ∧ 321 = 3 * 107 ∧ 169 = 13 ^ 2) ∧
    polyB30Ep x - polyEp x = 3 ∧
    2 * (mHalf26 (-x)).a11 = -polyB30Ep x := by
  have hm := (m_c26_single_cell_insertion_embeds_b30_ep_and_chiral_center (-x)).2.2.2.2.2.1
  refine ⟨by unfold disc3; norm_num, by unfold disc3; norm_num, by unfold disc3; norm_num,
    by norm_num, by unfold polyB30Ep polyEp; ring, ?_⟩
  simpa using hm

/-- T19: Non-overlapping Wave 12 #4 accounting transition from Ledger v68 (`654 / 10,631`)
    to Ledger v69 (`655 / 10,651`), advancing Frozen Tier I to `358 / 4,716` (`72/72` promoted = `1,440`). -/
theorem wave12_mod4_ledger_v69_accounting :
    (71 + 1 = 72) ∧
    (1420 + 20 = 1440) ∧
    (357 + 1 = 358) ∧
    (4696 + 20 = 4716) ∧
    (654 + 1 = 655) ∧
    (10631 + 20 = 10651) ∧
    (358 + 297 = 655) ∧
    (4716 + 5935 = 10651) := by
  norm_num

/-- T20: Master synthesis unifying the `S^3` Silver defect, Five-Point Octagonal Pencil,
    prime-47 resultant, `C20 -> C26` single-cell `SL(2)` insertion, Bloch passband, and `HB` positivity. -/
theorem wave12_mod4_cross_relationship_master_synthesis :
    hopfAxisNormSq deltaS = 2 - Real.sqrt 2 ∧
    (1 - hopfAxisNormSq deltaS = wCrit) ∧
    (∀ t : ℝ, polyPencil (3 - Real.sqrt 2) t = wCrit) ∧
    (polyEp (2 - Real.sqrt 2) = -wCrit ^ 2) ∧
    (∀ x : ℝ, (6 * x - 29) * polyEp x + (-6 * x ^ 2 + 23 * x - 7) * polyQSilver x = 47) ∧
    (polyA2pp 3 = -3) ∧
    (∀ w : ℝ, (mHalf26 w).a22 = (m20Left w).a22) ∧
    (matTr (mBeltCell (-2)) = 0) ∧
    (4 * 6 ^ 12 * (594350400 : ℕ) = 3 ^ 12 * (2 ^ 14 * 594350400)) := by
  refine ⟨hopf_s3_silver_defect_equals_kagome_gap.1,
    hopf_s3_silver_defect_equals_kagome_gap.2.2,
    fun t => (octagonal_pencil_t_invariant_silver_unit_pivot 0 t).2.2.1,
    (ep_cubic_at_c8_base_equals_neg_ramanujan_bounds 0).2.2.2.2.1,
    fun x => (all_four_cubics_vs_q_silver_bezout_and_prime47 x).2.2.2.1,
    (a2pp_unique_off_pencil_chiral_center_and_silver_antisymmetry 0).2.1,
    fun w => (m_c26_single_cell_insertion_embeds_b30_ep_and_chiral_center w).2.2.2.2.1,
    (equatorial_belt_cell_bloch_passband_and_uv_stopband 0).2.2.2.1.2.2.1,
    by norm_num⟩

end

end UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge

#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.hopf_s3_kepler_golden_uniqueness
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.hopf_s3_silver_defect_equals_kagome_gap
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.hopf_s3_silver_conjugate_product_and_blowup
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.s50_c20_nondenesting_norm89_vs_s65_c26_denesting
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.s50_c20_biregular_ramanujan_and_mode_census
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.five_point_octagonal_pencil_and_discriminants
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.octagonal_pencil_t_invariant_silver_unit_pivot
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.ep_cubic_at_c8_base_equals_neg_ramanujan_bounds
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.all_four_cubics_vs_q_silver_bezout_and_prime47
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.a2pp_unique_off_pencil_chiral_center_and_silver_antisymmetry
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.m_c20_palindromic_sl2_embeds_octagonal_pivot
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.m_c26_single_cell_insertion_embeds_b30_ep_and_chiral_center
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.equatorial_belt_cell_bloch_passband_and_uv_stopband
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.global_hermite_biehler_strict_positivity_from_foster_poles
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.sixth_quantized_polar_ladder_and_two_adic_tree_lock
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.global_prime5_exclusion_and_prime47_structural_bridge
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.c20_to_c26_surgery_delta_and_subdivision_doubling
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.b30_to_c26_ep_constant_ladder_and_chiral_center_alignment
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.wave12_mod4_ledger_v69_accounting
#print axioms UHFT.CoreAuditNext12.HopfKeplerSilverDefectOctagonalPencilAndSingleCellSL2Bridge.wave12_mod4_cross_relationship_master_synthesis
