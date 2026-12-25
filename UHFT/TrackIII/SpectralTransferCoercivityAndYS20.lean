import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace UHFT.TrackIII.SpectralTransferCoercivityAndYS20

/-- Quadratic form ⟨v, Q v⟩ on ℝⁿ. -/
noncomputable def quadForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  dotProduct v (Q.mulVec v)

/-- Square-factorized Gram operator Q = Bᵀ B on Y_S. -/
def gramOp {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  B.transpose * B

/-- Coercivity predicate: ⟨v, Q v⟩ ≥ c ‖v‖² for all v. -/
def isCoercive {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) : Prop :=
  ∀ v : Fin n → ℝ, c * dotProduct v v ≤ quadForm Q v

/-- Operator domination Q₁ ≤ Q₂ in the Loewner quadratic-form order. -/
def loewnerLe {n : ℕ} (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ v : Fin n → ℝ, quadForm Q₁ v ≤ quadForm Q₂ v

/-- Theorem 264.1: Exact square-factorization identity ⟨v, (Bᵀ B) v⟩ = ‖B v‖². -/
theorem gramOp_quadForm_eq_norm_sq {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    quadForm (gramOp B) v = dotProduct (B.mulVec v) (B.mulVec v) := by
  simp only [quadForm, gramOp]
  rw [← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Theorem 264.2: Every square-factorized operator Q = Bᵀ B on Y_S is positive semidefinite. -/
theorem gramOp_pos_semidef {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    0 ≤ quadForm (gramOp B) v := by
  rw [gramOp_quadForm_eq_norm_sq]
  simp only [dotProduct]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)

/-- Theorem 264.3: Every square-factorized operator Q = Bᵀ B is symmetric (Qᵀ = Q). -/
theorem gramOp_symmetric {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    (gramOp B).transpose = gramOp B := by
  simp only [gramOp, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Theorem 264.4: Kernel equivalence: ⟨v, (Bᵀ B) v⟩ = 0 iff B v = 0. -/
theorem gramOp_quadForm_zero_iff {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    quadForm (gramOp B) v = 0 ↔ B.mulVec v = 0 := by
  rw [gramOp_quadForm_eq_norm_sq]
  constructor
  · intro h
    ext i
    have hsum : ∑ j : Fin m, B.mulVec v j * B.mulVec v j = 0 := h
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ B.mulVec v j * B.mulVec v j :=
      fun j _ => mul_self_nonneg _
    have hi := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hsum i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · intro h
    rw [h]
    simp [dotProduct]

/-- Theorem 264.5: Coercivity is monotone upward in the Loewner order (Q₁ ≤ Q₂). -/
theorem coercive_monotone_loewner {n : ℕ} (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hc : isCoercive Q₁ c) (hle : loewnerLe Q₁ Q₂) : isCoercive Q₂ c := by
  intro v
  exact le_trans (hc v) (hle v)

/-- Theorem 264.6: Coercive operator with c > 0 is strictly positive on every nonzero vector. -/
theorem coercive_strict_pos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hc : isCoercive Q c) (hcpos : 0 < c) (v : Fin n → ℝ) (hv : v ≠ 0) :
    0 < quadForm Q v := by
  have hvnorm : 0 < dotProduct v v := by
    by_contra hle
    push Not at hle
    have h0 : dotProduct v v = 0 := by
      have hnn : 0 ≤ dotProduct v v := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
      linarith
    apply hv
    ext i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ v j * v j :=
      fun j _ => mul_self_nonneg _
    have hi := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp h0 i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  have hq := hc v
  have hmul : 0 < c * dotProduct v v := mul_pos hcpos hvnorm
  linarith

/-- Theorem 264.7: Coercive operator with c > 0 has trivial kernel (Q v = 0 → v = 0). -/
theorem coercive_trivial_kernel {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hc : isCoercive Q c) (hcpos : 0 < c) (v : Fin n → ℝ) (hq : Q.mulVec v = 0) :
    v = 0 := by
  by_contra hv
  have hpos := coercive_strict_pos Q c hc hcpos v hv
  have hzero : quadForm Q v = 0 := by
    simp only [quadForm, hq, dotProduct_zero]
  linarith

/-- Theorem 264.8: Weakening coercivity constant c' ≤ c preserves coercivity. -/
theorem coercive_weaken_const {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c c' : ℝ)
    (hc : isCoercive Q c) (hle : c' ≤ c) : isCoercive Q c' := by
  intro v
  have hnn : 0 ≤ dotProduct v v := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hmul : c' * dotProduct v v ≤ c * dotProduct v v := mul_le_mul_of_nonneg_right hle hnn
  exact le_trans hmul (hc v)

/-- Theorem 264.9: Additivity of coercivity constants Q₁ + Q₂. -/
theorem coercive_add {n : ℕ} (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) (c₁ c₂ : ℝ)
    (h1 : isCoercive Q₁ c₁) (h2 : isCoercive Q₂ c₂) :
    isCoercive (Q₁ + Q₂) (c₁ + c₂) := by
  intro v
  simp only [quadForm, Matrix.add_mulVec, dotProduct_add]
  have a1 := h1 v
  have a2 := h2 v
  simp only [quadForm] at a1 a2
  linarith

/-- Theorem 264.10: Positive scaling of coercivity α Q has constant α c. -/
theorem coercive_smul {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (α c : ℝ)
    (hα : 0 ≤ α) (hc : isCoercive Q c) : isCoercive (α • Q) (α * c) := by
  intro v
  simp only [quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hv := hc v
  simp only [quadForm] at hv
  have h := mul_le_mul_of_nonneg_left hv hα
  linarith

/-- Theorem 264.11: Loewner order is reflexive. -/
theorem loewnerLe_refl {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : loewnerLe Q Q :=
  fun _ => le_rfl

/-- Theorem 264.12: Loewner order is transitive. -/
theorem loewnerLe_trans {n : ℕ} (Q₁ Q₂ Q₃ : Matrix (Fin n) (Fin n) ℝ)
    (h12 : loewnerLe Q₁ Q₂) (h23 : loewnerLe Q₂ Q₃) : loewnerLe Q₁ Q₃ :=
  fun v => le_trans (h12 v) (h23 v)

/-- Theorem 264.13: Gram operator of a scaled matrix (α B) scales quadratically by α². -/
theorem gramOp_smul {m n : ℕ} (α : ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    gramOp (α • B) = (α ^ 2) • gramOp B := by
  simp only [gramOp, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

/-- Theorem 264.14: Adding a positive-semidefinite Gram perturbation Bᵀ B preserves coercivity. -/
theorem coercive_add_gramOp {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (hc : isCoercive Q c) :
    isCoercive (Q + gramOp B) c := by
  intro v
  simp only [quadForm, Matrix.add_mulVec, dotProduct_add]
  have h1 := hc v
  have h2 := gramOp_pos_semidef B v
  simp only [quadForm] at h1 h2
  linarith

/-- Theorem 264.15: Q^{1/2} coercivity via Bᵀ B factorization: ‖B v‖² ≥ c ‖v‖² implies Q-coercivity. -/
theorem q_half_coercivity_implies_q_coercivity {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (h : ∀ v : Fin n → ℝ, c * dotProduct v v ≤ dotProduct (B.mulVec v) (B.mulVec v)) :
    isCoercive (gramOp B) c := by
  intro v
  rw [gramOp_quadForm_eq_norm_sq]
  exact h v

/-- Theorem 264.16: Identity matrix is coercive with constant c = 1. -/
theorem one_coercive : isCoercive (1 : Matrix (Fin n) (Fin n) ℝ) 1 := by
  intro v
  simp [quadForm]

/-- Theorem 264.17: Quadratic form of zero matrix vanishes identically. -/
theorem zero_quadForm (v : Fin n → ℝ) :
    quadForm (0 : Matrix (Fin n) (Fin n) ℝ) v = 0 := by
  simp [quadForm]

/-- Theorem 264.18: Spectral transfer Rayleigh lower bound under Q_L ≤ Q_{L'}. -/
theorem spectral_transfer_rayleigh_lower_bound {n : ℕ}
    (Q1 Q2 : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (hle : loewnerLe Q1 Q2)
    (c : ℝ) (hc : c * dotProduct v v ≤ quadForm Q1 v) :
    c * dotProduct v v ≤ quadForm Q2 v :=
  le_trans hc (hle v)

/-- Theorem 264.19: Gram operator of zero matrix is zero. -/
theorem gramOp_zero (m n : ℕ) :
    gramOp (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [gramOp]

/-- Theorem 264.20: Diagonal Gram operator of identity equals identity. -/
theorem gramOp_one (n : ℕ) :
    gramOp (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simp [gramOp]

#print axioms gramOp_quadForm_eq_norm_sq
#print axioms gramOp_pos_semidef
#print axioms gramOp_symmetric
#print axioms gramOp_quadForm_zero_iff
#print axioms coercive_monotone_loewner
#print axioms coercive_strict_pos
#print axioms coercive_trivial_kernel
#print axioms coercive_weaken_const
#print axioms coercive_add
#print axioms coercive_smul
#print axioms loewnerLe_refl
#print axioms loewnerLe_trans
#print axioms gramOp_smul
#print axioms coercive_add_gramOp
#print axioms q_half_coercivity_implies_q_coercivity
#print axioms one_coercive
#print axioms zero_quadForm
#print axioms spectral_transfer_rayleigh_lower_bound
#print axioms gramOp_zero
#print axioms gramOp_one

end UHFT.TrackIII.SpectralTransferCoercivityAndYS20
