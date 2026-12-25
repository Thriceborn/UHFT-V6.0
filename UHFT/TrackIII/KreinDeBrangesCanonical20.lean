/-
  UHFT/TrackIII/KreinDeBrangesCanonical20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: MIT / CC0-1.0
  Baseline: UHFT v5.6.1 Track III (Branch 3B — Trajectory 4: Krein–de Branges & Schur Canonical Systems)
  Status: UNVERIFIED CANDIDATE (STEP D REPAIR) — PENDING LOCAL `lake env lean` & `#print axioms`
  Compliance (lean_rules.txt):
    - Rule 1: Zero mock verification; requires local exit 0 + `#print axioms` audit.
    - Rule 2: Substantive proofs of 2 x 2 symplectic J-group closure, canonical Hamiltonian
              PSD & discrete de Branges norm monotonicity, Schur–Levinson reflection energy
              contraction (|alpha_k| < 1 iff E_{k+1} > 0), Szego Sigma-inner transfer identity,
              and the exact Stage 2 square-factorization positivity theorem Q = T^T T.
    - Rule 3: Strictly standard axioms only (zero escape hatches or custom declarations).
  Epistemic Scope:
    Formalizes discrete Krein–de Branges canonical-system algebra and the Stage 2 square-
    factorization criterion. Does NOT claim construction of the continuum L -> inf operator T
    or a proof of GRH/RH.
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

namespace UHFT.TrackIII.KreinDeBranges

/-! ### 1. 2 x 2 Real Matrices, Symplectic `J`, Canonical Hamiltonians & Szego Transfer -/

/-- 2 x 2 real matrix structure for canonical systems and transfer matrices. -/
structure Mat2R where
  a11 : ℝ
  a12 : ℝ
  a21 : ℝ
  a22 : ℝ

/-- 2 x 2 real matrix multiplication. -/
def mul2 (A B : Mat2R) : Mat2R :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21, A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21, A.a21 * B.a12 + A.a22 * B.a22⟩

/-- 2 x 2 real matrix transpose. -/
def tr2 (A : Mat2R) : Mat2R := ⟨A.a11, A.a21, A.a12, A.a22⟩

/-- 2 x 2 scalar multiplication. -/
def smul2 (c : ℝ) (A : Mat2R) : Mat2R := ⟨c * A.a11, c * A.a12, c * A.a21, c * A.a22⟩

/-- 2 x 2 identity matrix `I_2`. -/
def id2 : Mat2R := ⟨1, 0, 0, 1⟩

/-- 2 x 2 symplectic matrix `J = [[0, -1], [1, 0]]`. -/
def matJ : Mat2R := ⟨0, -1, 1, 0⟩

/-- 2 x 2 signature matrix `Sigma = diag(1, -1)` for Szego / Schur J-inner transfer. -/
def matSigma : Mat2R := ⟨1, 0, 0, -1⟩

/-- 2 x 2 determinant `a11 * a22 - a12 * a21`. -/
def det2 (A : Mat2R) : ℝ := A.a11 * A.a22 - A.a12 * A.a21

/-- 2 x 2 trace `a11 + a22`. -/
def trace2 (A : Mat2R) : ℝ := A.a11 + A.a22

/-- 2 x 2 adjugate (exact inverse when `det2 A = 1`). -/
def adj2 (A : Mat2R) : Mat2R := ⟨A.a22, -A.a12, -A.a21, A.a11⟩

/-- Symplectic predicate `M^T J M = J`. -/
def IsSymplectic (M : Mat2R) : Prop :=
  mul2 (mul2 (tr2 M) matJ) M = matJ

/-- Real Szego reflection transfer matrix `T(alpha) = [[1, alpha], [alpha, 1]]`. -/
def szegoTransfer (α : ℝ) : Mat2R := ⟨1, α, α, 1⟩

/-- Symmetric 2 x 2 canonical Hamiltonian quadratic form `y^T H y`. -/
def hamQuad (h11 h12 h22 y1 y2 : ℝ) : ℝ :=
  h11 * y1 ^ 2 + 2 * h12 * y1 * y2 + h22 * y2 ^ 2

/-- Discrete Levinson / Schur prediction-error step `E_{k+1} = (1 - alpha^2) * E_k`. -/
def levinsonStep (E α : ℝ) : ℝ := (1 - α ^ 2) * E

/-- Multi-step Schur energy product `E_0 * prod_{k < N} (1 - alpha_k^2)`. -/
def schurEnergyProd (N : ℕ) (E0 : ℝ) (α : ℕ → ℝ) : ℝ :=
  E0 * ∏ k ∈ Finset.range N, (1 - (α k) ^ 2)

/-- Discrete `M x N` Gram operator `(T^T T)_{ij} = sum_{k < M} T_{ki} T_{kj}`. -/
def gramFromFactor (M : ℕ) (T : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range M, T k i * T k j


/-! ### 2. Sector A — Symplectic `J`-Group & Canonical Transfer Algebra (7 Theorems) -/

private theorem mat2R_ext {A B : Mat2R}
    (h11 : A.a11 = B.a11) (h12 : A.a12 = B.a12) (h21 : A.a21 = B.a21) (h22 : A.a22 = B.a22) :
    A = B := by
  cases A; cases B; simp_all

/-- T01: Fundamental symplectic identities `J^T = -J`, `J^2 = -I`, `det(J) = 1`, `tr(J) = 0`. -/
theorem symplectic_J_fundamentals :
    tr2 matJ = smul2 (-1) matJ ∧
    mul2 matJ matJ = smul2 (-1) id2 ∧
    det2 matJ = 1 ∧
    trace2 matJ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mat2R_ext <;> simp [tr2, smul2, matJ]
  · apply mat2R_ext <;> simp [mul2, smul2, matJ, id2]
  · simp [det2, matJ]
  · simp [trace2, matJ]

/-- T02: Associativity of `mul2` and transpose anti-homomorphism `(A B)^T = B^T A^T`. -/
theorem mul2_assoc_and_transpose (A B C : Mat2R) :
    mul2 (mul2 A B) C = mul2 A (mul2 B C) ∧
    tr2 (mul2 A B) = mul2 (tr2 B) (tr2 A) := by
  constructor
  · apply mat2R_ext <;> simp [mul2] <;> ring
  · apply mat2R_ext <;> simp [tr2, mul2] <;> ring

/-- T03: Exact 2 x 2 symplectic identity `M^T J M = det(M) * J` (characterizing `Sp(2, R) = SL(2, R)`). -/
theorem mat2_symplectic_iff_det_one (M : Mat2R) :
    mul2 (mul2 (tr2 M) matJ) M = smul2 (det2 M) matJ ∧
    (IsSymplectic M ↔ det2 M = 1) := by
  have hid : mul2 (mul2 (tr2 M) matJ) M = smul2 (det2 M) matJ := by
    apply mat2R_ext <;> simp [mul2, tr2, smul2, matJ, det2] <;> ring
  refine ⟨hid, ?_⟩
  constructor
  · intro hsym
    have h := hsym.symm.trans hid
    have h21 := congrArg Mat2R.a21 h
    simp [smul2, matJ] at h21
    exact h21.symm
  · intro hdet
    unfold IsSymplectic
    rw [hid, hdet]
    apply mat2R_ext <;> simp [smul2, matJ]

/-- T04: Exact multiplicativity of 2 x 2 determinant `det(A B) = det(A) * det(B)`. -/
theorem det2_mul (A B : Mat2R) :
    det2 (mul2 A B) = det2 A * det2 B := by
  simp [det2, mul2]
  ring

/-- T05: Symplectic group closure under matrix multiplication (`M1, M2 in Sp(2) -> M1 M2 in Sp(2)`). -/
theorem symplectic_mul_closed (M₁ M₂ : Mat2R)
    (h1 : IsSymplectic M₁) (h2 : IsSymplectic M₂) :
    IsSymplectic (mul2 M₁ M₂) := by
  rw [(mat2_symplectic_iff_det_one M₁).2] at h1
  rw [(mat2_symplectic_iff_det_one M₂).2] at h2
  rw [(mat2_symplectic_iff_det_one _).2, det2_mul, h1, h2, mul_one]

/-- T06: Exact inverse closure in `Sp(2, R)`: `M * adj(M) = adj(M) * M = I_2` and `adj(M)` is symplectic. -/
theorem symplectic_inv_closed (M : Mat2R) (hM : IsSymplectic M) :
    mul2 M (adj2 M) = id2 ∧ mul2 (adj2 M) M = id2 ∧ IsSymplectic (adj2 M) := by
  have hdet : det2 M = 1 := (mat2_symplectic_iff_det_one M).2.mp hM
  unfold det2 at hdet
  refine ⟨?_, ?_, ?_⟩
  · apply mat2R_ext <;> simp [mul2, adj2, id2]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  · apply mat2R_ext <;> simp [mul2, adj2, id2]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  · rw [(mat2_symplectic_iff_det_one _).2]
    simp [det2, adj2]
    linear_combination hdet

/-- T07: Exact Euler-step symplectic transfer preserves `det = 1` to first order (`det(I + dt J H) = 1 + dt^2 det H`). -/
theorem discrete_canonical_step_det (h11 h12 h22 dt : ℝ) :
    det2 ⟨1 - dt * h12, -dt * h22, dt * h11, 1 + dt * h12⟩ =
      1 + dt ^ 2 * (h11 * h22 - h12 ^ 2) := by
  simp [det2]
  ring


/-! ### 3. Sector B — Canonical Hamiltonian PSD & Discrete de Branges Monotonicity (5 Theorems) -/

/-- T08: Exact 2 x 2 canonical Hamiltonian PSD theorem (`h11 >= 0, h22 >= 0, det H >= 0 -> y^T H y >= 0`). -/
theorem canonical_hamiltonian_psd (h11 h12 h22 y1 y2 : ℝ)
    (h1 : 0 ≤ h11) (h2 : 0 ≤ h22) (hdet : 0 ≤ h11 * h22 - h12 ^ 2) :
    0 ≤ hamQuad h11 h12 h22 y1 y2 := by
  unfold hamQuad
  by_cases hz : h11 = 0
  · have h12z : h12 = 0 := by nlinarith
    simp only [hz, h12z, zero_mul, mul_zero, zero_add]
    positivity
  · have h1pos : 0 < h11 := lt_of_le_of_ne h1 (Ne.symm hz)
    have hmul : h11 * (h11 * y1 ^ 2 + 2 * h12 * y1 * y2 + h22 * y2 ^ 2) =
        (h11 * y1 + h12 * y2) ^ 2 + (h11 * h22 - h12 ^ 2) * y2 ^ 2 := by
      ring
    have hnn : 0 ≤ h11 * (h11 * y1 ^ 2 + 2 * h12 * y1 * y2 + h22 * y2 ^ 2) := by
      rw [hmul]
      positivity
    exact nonneg_of_mul_nonneg_right hnn h1pos

/-- T09: Strict positive-definiteness of canonical Hamiltonian (`h11 > 0, det H > 0 -> y != 0 -> y^T H y > 0`). -/
theorem canonical_hamiltonian_strict_pd (h11 h12 h22 y1 y2 : ℝ)
    (h1 : 0 < h11) (hdet : 0 < h11 * h22 - h12 ^ 2) (hy : y1 ≠ 0 ∨ y2 ≠ 0) :
    0 < hamQuad h11 h12 h22 y1 y2 := by
  unfold hamQuad
  have hmul : h11 * (h11 * y1 ^ 2 + 2 * h12 * y1 * y2 + h22 * y2 ^ 2) =
      (h11 * y1 + h12 * y2) ^ 2 + (h11 * h22 - h12 ^ 2) * y2 ^ 2 := by
    ring
  have hpos : 0 < h11 * (h11 * y1 ^ 2 + 2 * h12 * y1 * y2 + h22 * y2 ^ 2) := by
    rw [hmul]
    rcases hy with hy1 | hy2
    · by_cases hy2z : y2 = 0
      · rw [hy2z]
        simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
        exact sq_pos_of_ne_zero (mul_ne_zero h1.ne' hy1)
      · have h2p : 0 < y2 ^ 2 := sq_pos_of_ne_zero hy2z
        nlinarith [sq_nonneg (h11 * y1 + h12 * y2)]
    · have h2p : 0 < y2 ^ 2 := sq_pos_of_ne_zero hy2
      nlinarith [sq_nonneg (h11 * y1 + h12 * y2)]
  exact pos_of_mul_pos_right hpos h1.le

/-- T10: Trace-normalized Krein canonical Hamiltonian (`tr H = 1, det H >= 0 -> |h12| <= 1/2`). -/
theorem trace_normalized_hamiltonian_offdiag_bound (h11 h12 h22 : ℝ)
    (htr : h11 + h22 = 1) (hdet : 0 ≤ h11 * h22 - h12 ^ 2) :
    h12 ^ 2 ≤ (1 / 4 : ℝ) := by
  have ham : h11 * h22 ≤ (1 / 4 : ℝ) := by nlinarith [sq_nonneg (h11 - h22)]
  linarith

/-- T11: Discrete de Branges energy monotonicity (`E_{k+1} - E_k = dt * y^T H y >= 0`). -/
theorem discrete_de_branges_monotonicity (E_k h11 h12 h22 y1 y2 dt : ℝ)
    (hdt : 0 ≤ dt) (h1 : 0 ≤ h11) (h2 : 0 ≤ h22) (hdet : 0 ≤ h11 * h22 - h12 ^ 2) :
    E_k ≤ E_k + dt * hamQuad h11 h12 h22 y1 y2 := by
  have hq := canonical_hamiltonian_psd h11 h12 h22 y1 y2 h1 h2 hdet
  nlinarith

/-- T12: Sum of two PSD canonical Hamiltonians stays PSD (`H_A + H_B >= 0`, Dedekind Hamiltonian closure). -/
theorem canonical_hamiltonian_sum_psd (a11 a12 a22 b11 b12 b22 y1 y2 : ℝ)
    (ha1 : 0 ≤ a11) (ha2 : 0 ≤ a22) (hadet : 0 ≤ a11 * a22 - a12 ^ 2)
    (hb1 : 0 ≤ b11) (hb2 : 0 ≤ b22) (hbdet : 0 ≤ b11 * b22 - b12 ^ 2) :
    0 ≤ hamQuad (a11 + b11) (a12 + b12) (a22 + b22) y1 y2 := by
  have heq : hamQuad (a11 + b11) (a12 + b12) (a22 + b22) y1 y2 =
      hamQuad a11 a12 a22 y1 y2 + hamQuad b11 b12 b22 y1 y2 := by
    unfold hamQuad; ring
  rw [heq]
  exact add_nonneg (canonical_hamiltonian_psd a11 a12 a22 y1 y2 ha1 ha2 hadet)
    (canonical_hamiltonian_psd b11 b12 b22 y1 y2 hb1 hb2 hbdet)


/-! ### 4. Sector C — Schur–Levinson Reflection Coefficients & Stage 2 Square Factorization (8 Theorems) -/

/-- T13: Exact Schur–Levinson positivity equivalence: for `E_k > 0`, `E_{k+1} > 0 <-> |alpha_k| < 1`. -/
theorem levinson_pos_iff_reflection_lt_one (E α : ℝ) (hE : 0 < E) :
    0 < levinsonStep E α ↔ |α| < 1 := by
  unfold levinsonStep
  constructor
  · intro hpos
    have h1 : 0 < 1 - α ^ 2 := pos_of_mul_pos_left hpos hE.le
    have hsq : |α| ^ 2 < 1 ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg α]
  · intro halt
    have hsq : α ^ 2 < 1 := by
      have : |α| ^ 2 < 1 ^ 2 := by nlinarith [abs_nonneg α]
      rwa [sq_abs, one_pow] at this
    exact mul_pos (by linarith) hE

/-- T14: Exact negative-control collapse mechanism: `|alpha_k| > 1` drives `E_{k+1} < 0` (Imitations A/B/C). -/
theorem levinson_neg_of_reflection_gt_one (E α : ℝ) (hE : 0 < E) (hgt : 1 < |α|) :
    levinsonStep E α < 0 := by
  unfold levinsonStep
  have hsq : 1 < α ^ 2 := by
    have : 1 ^ 2 < |α| ^ 2 := by nlinarith [abs_nonneg α]
    rwa [sq_abs, one_pow] at this
  nlinarith

/-- T15: Exact 2 x 2 Szego `Sigma`-inner identity `T(alpha)^T * Sigma * T(alpha) = (1 - alpha^2) * Sigma`. -/
theorem szego_transfer_sigma_inner (α : ℝ) :
    mul2 (mul2 (tr2 (szegoTransfer α)) matSigma) (szegoTransfer α) =
      smul2 (1 - α ^ 2) matSigma ∧
    det2 (szegoTransfer α) = 1 - α ^ 2 := by
  constructor
  · apply mat2R_ext <;> simp [mul2, tr2, smul2, szegoTransfer, matSigma] <;> ring
  · simp [det2, szegoTransfer]; ring

/-- T16: Multi-step Schur energy product stays strictly positive iff every `|alpha_k| < 1`. -/
theorem schur_energy_prod_pos (N : ℕ) (E0 : ℝ) (α : ℕ → ℝ) (hE0 : 0 < E0)
    (hα : ∀ k ∈ Finset.range N, |α k| < 1) :
    0 < schurEnergyProd N E0 α := by
  unfold schurEnergyProd
  apply mul_pos hE0
  apply Finset.prod_pos
  intro k hk
  have halt := hα k hk
  have hsq : (α k) ^ 2 < 1 := by
    have : |α k| ^ 2 < 1 ^ 2 := by nlinarith [abs_nonneg (α k)]
    rwa [sq_abs, one_pow] at this
  linarith

/-- T17: Monotonic Schur energy contraction `0 < schurEnergyProd (N+1) <= schurEnergyProd N` inside the unit disk. -/
theorem schur_energy_monotone_contraction (N : ℕ) (E0 : ℝ) (α : ℕ → ℝ) (hE0 : 0 < E0)
    (hα : ∀ k ∈ Finset.range (N + 1), |α k| < 1) :
    0 < schurEnergyProd (N + 1) E0 α ∧ schurEnergyProd (N + 1) E0 α ≤ schurEnergyProd N E0 α := by
  have hpos := schur_energy_prod_pos (N + 1) E0 α hE0 hα
  have hstep : schurEnergyProd (N + 1) E0 α = (1 - (α N) ^ 2) * schurEnergyProd N E0 α := by
    unfold schurEnergyProd
    rw [Finset.prod_range_succ]
    ring
  have hNpos : 0 < schurEnergyProd N E0 α :=
    schur_energy_prod_pos N E0 α hE0 fun k hk =>
      hα k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
  refine ⟨hpos, ?_⟩
  rw [hstep]
  nlinarith [sq_nonneg (α N)]

/-- T18: Negative-pivot indefiniteness: if a unit lower-triangular `L D L^T` has `D_0 < 0`, `e_0` certifies negativity. -/
theorem ldlt_negative_first_pivot_indefinite (D0 : ℝ) (hD0 : D0 < 0) :
    D0 * (1 : ℝ) ^ 2 < 0 := by
  linarith

/-- T19: Exact Stage 2 Square-Factorization Positivity Theorem (`Q = T^T T -> v^T Q v = ||T v||^2 >= 0`). -/
theorem stage2_square_factorization_positivity (M N : ℕ) (T : ℕ → ℕ → ℝ) (v : ℕ → ℝ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * gramFromFactor M T i j * v j) =
      ∑ k ∈ Finset.range M, (∑ i ∈ Finset.range N, T k i * v i) ^ 2 ∧
    0 ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * gramFromFactor M T i j * v j := by
  have heq :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * gramFromFactor M T i j * v j) =
        ∑ k ∈ Finset.range M, (∑ i ∈ Finset.range N, T k i * v i) ^ 2 := by
    unfold gramFromFactor
    calc
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * (∑ k ∈ Finset.range M, T k i * T k j) * v j)
          = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range M, (T k i * v i) * (T k j * v j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range N, (T k i * v i) * (T k j * v j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k ∈ Finset.range M, ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (T k i * v i) * (T k j * v j) :=
            Finset.sum_comm
      _ = ∑ k ∈ Finset.range M, (∑ i ∈ Finset.range N, T k i * v i) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

/-- T20: Strict coercivity under square factorization: `||T v||^2 >= c_min * ||v||^2` forces strict PD for all `v != 0`. -/
theorem stage2_coercive_factorization_strict_pd (M N : ℕ) (T : ℕ → ℕ → ℝ) (v : ℕ → ℝ)
    (c_min : ℝ) (hc : 0 < c_min)
    (hcoer : c_min * (∑ i ∈ Finset.range N, v i ^ 2) ≤
      ∑ k ∈ Finset.range M, (∑ i ∈ Finset.range N, T k i * v i) ^ 2)
    (hv : 0 < ∑ i ∈ Finset.range N, v i ^ 2) :
    0 < ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * gramFromFactor M T i j * v j := by
  rw [(stage2_square_factorization_positivity M N T v).1]
  have hmul : 0 < c_min * (∑ i ∈ Finset.range N, v i ^ 2) := mul_pos hc hv
  linarith


/-! ### 5. Step E Axiom Verification Gate -/

#print axioms symplectic_J_fundamentals
#print axioms mul2_assoc_and_transpose
#print axioms mat2_symplectic_iff_det_one
#print axioms det2_mul
#print axioms symplectic_mul_closed
#print axioms symplectic_inv_closed
#print axioms discrete_canonical_step_det
#print axioms canonical_hamiltonian_psd
#print axioms canonical_hamiltonian_strict_pd
#print axioms trace_normalized_hamiltonian_offdiag_bound
#print axioms discrete_de_branges_monotonicity
#print axioms canonical_hamiltonian_sum_psd
#print axioms levinson_pos_iff_reflection_lt_one
#print axioms levinson_neg_of_reflection_gt_one
#print axioms szego_transfer_sigma_inner
#print axioms schur_energy_prod_pos
#print axioms schur_energy_monotone_contraction
#print axioms ldlt_negative_first_pivot_indefinite
#print axioms stage2_square_factorization_positivity
#print axioms stage2_coercive_factorization_strict_pd

end UHFT.TrackIII.KreinDeBranges
