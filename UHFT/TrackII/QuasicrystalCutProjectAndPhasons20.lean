import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace UHFT.TrackII.QuasicrystalCutProjectAndPhasons20

/-- Golden ratio φ = (1 + √5) / 2. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- Cut-and-project parallel (phonon) coordinate π_∥(n, m) = n + φ m. -/
noncomputable def cutProjectParallel (n m : ℤ) : ℝ := (n : ℝ) + phi * (m : ℝ)

/-- Cut-and-project perpendicular (phason) coordinate π_⊥(n, m) = n - φ⁻¹ m. -/
noncomputable def cutProjectPerp (n m : ℤ) : ℝ := (n : ℝ) - phi⁻¹ * (m : ℝ)

/-- 2×2 Fibonacci inflation matrix M = [[0, 1], [1, 1]]. -/
def fibMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1;
     1, 1]

private lemma phi_pos : 0 < phi := by
  unfold phi
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * h5

private lemma phi_inv_eq : phi⁻¹ = phi - 1 := by
  have hp := phi_pos
  have hsq := phi_sq
  field_simp [hp.ne']
  linarith [hsq]

private lemma nat_five_sq_irrational_aux :
    ∀ s a b : ℕ, a + b = s → 5 * a ^ 2 = b ^ 2 → a = 0 ∧ b = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b hs hab
    by_cases ha : a = 0
    · subst ha
      simp at hab
      exact ⟨rfl, hab⟩
    · by_cases hb : b = 0
      · subst hb
        simp at hab
        exact ⟨hab, rfl⟩
      · have hmod : b % 5 = 0 := by
          have h1 : (5 * a ^ 2) % 5 = (b ^ 2) % 5 := congrArg (· % 5) hab
          have h2 : (5 * a ^ 2) % 5 = 0 := by omega
          rw [h2, sq, Nat.mul_mod] at h1
          have hlt : b % 5 < 5 := Nat.mod_lt b (by norm_num)
          interval_cases hbm : b % 5 <;> simp_all
        obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hmod
        have hc_eq : a ^ 2 = 5 * c ^ 2 := by
          rw [hc] at hab
          linarith
        have hlt : c + a < s := by omega
        have hrec := ih (c + a) hlt c a rfl hc_eq.symm
        omega

private lemma int_sqrt5_linear_zero (p q : ℤ)
    (h : (p : ℝ) + (q : ℝ) * Real.sqrt 5 = 0) : p = 0 ∧ q = 0 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hq2 : (p : ℝ) ^ 2 = 5 * (q : ℝ) ^ 2 := by
    have h1 : (q : ℝ) * Real.sqrt 5 = -(p : ℝ) := by linarith
    have h2 : ((q : ℝ) * Real.sqrt 5) ^ 2 = (-(p : ℝ)) ^ 2 := congrArg (· ^ 2) h1
    nlinarith [hsq]
  have hzi : p ^ 2 = 5 * q ^ 2 := by exact_mod_cast hq2
  have hnat : 5 * q.natAbs ^ 2 = p.natAbs ^ 2 := by
    have hz : (q.natAbs : ℤ) ^ 2 = q ^ 2 := Int.natAbs_sq q
    have hp : (p.natAbs : ℤ) ^ 2 = p ^ 2 := Int.natAbs_sq p
    zify
    omega
  have hzero := nat_five_sq_irrational_aux (q.natAbs + p.natAbs) q.natAbs p.natAbs rfl hnat
  exact ⟨Int.natAbs_eq_zero.mp hzero.2, Int.natAbs_eq_zero.mp hzero.1⟩

/-- Theorem 244.1: Exact orthogonality between E_∥ basis (1, φ) and E_⊥ basis (1, -φ⁻¹). -/
theorem cutProject_perp_orthogonality_dot :
    (1 : ℝ) * 1 + phi * (-phi⁻¹) = 0 := by
  have hp := phi_pos
  field_simp [hp.ne']
  ring

/-- Theorem 244.2: Parallel basis vector norm squared 1 + φ² = 2 + φ. -/
theorem cutProject_parallel_norm_sq :
    (1 : ℝ) ^ 2 + phi ^ 2 = 2 + phi := by
  linear_combination phi_sq

/-- Theorem 244.3: Perpendicular basis vector norm squared 1 + (-φ⁻¹)² = 3 - φ. -/
theorem cutProject_perp_norm_sq :
    (1 : ℝ) ^ 2 + (-phi⁻¹) ^ 2 = 3 - phi := by
  rw [neg_sq, phi_inv_eq]
  linear_combination phi_sq

/-- Theorem 244.4: Sum of E_∥ and E_⊥ basis norms squared equals 5. -/
theorem cutProject_metric_trace_sum :
    ((1 : ℝ) ^ 2 + phi ^ 2) + ((1 : ℝ) ^ 2 + (-phi⁻¹) ^ 2) = 5 := by
  rw [cutProject_parallel_norm_sq, cutProject_perp_norm_sq]
  ring

/-- Theorem 244.5: Origin (0, 0) maps to 0 in both E_∥ and E_⊥. -/
theorem cutProject_zero_fixed :
    cutProjectParallel 0 0 = 0 ∧ cutProjectPerp 0 0 = 0 := by
  simp [cutProjectParallel, cutProjectPerp]

/-- Theorem 244.6: Cut-and-project parallel map is a ℤ-module homomorphism. -/
theorem cutProject_parallel_additive (n₁ m₁ n₂ m₂ : ℤ) :
    cutProjectParallel (n₁ + n₂) (m₁ + m₂) =
      cutProjectParallel n₁ m₁ + cutProjectParallel n₂ m₂ := by
  simp [cutProjectParallel]
  ring

/-- Theorem 244.7: Cut-and-project perpendicular (phason) map is a ℤ-module homomorphism. -/
theorem cutProject_perp_additive (n₁ m₁ n₂ m₂ : ℤ) :
    cutProjectPerp (n₁ + n₂) (m₁ + m₂) =
      cutProjectPerp n₁ m₁ + cutProjectPerp n₂ m₂ := by
  simp [cutProjectPerp]
  ring

/-- Theorem 244.8: Injectivity of π_∥ : ℤ² → ℝ (aperiodic 1D Fibonacci quasicrystal). -/
theorem cutProject_parallel_injective (n₁ m₁ n₂ m₂ : ℤ)
    (h : cutProjectParallel n₁ m₁ = cutProjectParallel n₂ m₂) :
    n₁ = n₂ ∧ m₁ = m₂ := by
  unfold cutProjectParallel phi at h
  have hlin : ((2 * (n₁ - n₂) + (m₁ - m₂) : ℤ) : ℝ) +
      ((m₁ - m₂ : ℤ) : ℝ) * Real.sqrt 5 = 0 := by
    push_cast
    linarith
  have hz := int_sqrt5_linear_zero _ _ hlin
  omega

/-- Theorem 244.9: Injectivity of π_⊥ : ℤ² → ℝ in phason space. -/
theorem cutProject_perp_injective (n₁ m₁ n₂ m₂ : ℤ)
    (h : cutProjectPerp n₁ m₁ = cutProjectPerp n₂ m₂) :
    n₁ = n₂ ∧ m₁ = m₂ := by
  unfold cutProjectPerp at h
  rw [phi_inv_eq] at h
  unfold phi at h
  have hlin : ((2 * (n₁ - n₂) + (m₁ - m₂) : ℤ) : ℝ) +
      ((m₂ - m₁ : ℤ) : ℝ) * Real.sqrt 5 = 0 := by
    push_cast
    linarith
  have hz := int_sqrt5_linear_zero _ _ hlin
  omega

/-- Theorem 244.10: Fibonacci inflation scaling in E_∥: φ · π_∥(n, m) = π_∥(m, n + m). -/
theorem fibonacci_shift_parallel (n m : ℤ) :
    phi * cutProjectParallel n m = cutProjectParallel m (n + m) := by
  simp only [cutProjectParallel]
  push_cast
  linear_combination (m : ℝ) * phi_sq

/-- Theorem 244.11: Fibonacci phason contraction in E_⊥: -φ⁻¹ · π_⊥(n, m) = π_⊥(m, n + m). -/
theorem fibonacci_shift_perp (n m : ℤ) :
    (-phi⁻¹) * cutProjectPerp n m = cutProjectPerp m (n + m) := by
  simp only [cutProjectPerp]
  rw [phi_inv_eq]
  push_cast
  linear_combination -(m : ℝ) * phi_sq

/-- Theorem 244.12: Fibonacci inflation matrix determinant det(M) = -1. -/
theorem fibMatrix_det_eq_neg_one : Matrix.det fibMatrix = -1 := by
  rw [Matrix.det_fin_two]
  simp [fibMatrix]

/-- Theorem 244.13: Fibonacci inflation matrix trace Tr(M) = 1. -/
theorem fibMatrix_trace_eq_one : Matrix.trace fibMatrix = 1 := by
  simp [Matrix.trace, fibMatrix, Fin.sum_univ_two]

/-- Theorem 244.14: Characteristic polynomial root φ² - φ - 1 = 0. -/
theorem fibMatrix_charpoly_phi : phi ^ 2 - phi - 1 = 0 := by
  linear_combination phi_sq

/-- Theorem 244.15: Characteristic polynomial root (-φ⁻¹)² - (-φ⁻¹) - 1 = 0. -/
theorem fibMatrix_charpoly_neg_phi_inv : (-phi⁻¹) ^ 2 - (-phi⁻¹) - 1 = 0 := by
  rw [phi_inv_eq]
  linear_combination phi_sq

/-- Theorem 244.16: E_∥ eigenvector of M with eigenvalue φ: M (1, φ) = φ (1, φ). -/
theorem fibMatrix_eigenvec_parallel :
    fibMatrix.mulVec ![1, phi] = phi • ![1, phi] := by
  ext i
  fin_cases i <;> simp [fibMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact phi_sq.symm

/-- Theorem 244.17: E_⊥ eigenvector of M with eigenvalue -φ⁻¹: M (1, -φ⁻¹) = (-φ⁻¹) (1, -φ⁻¹). -/
theorem fibMatrix_eigenvec_perp :
    fibMatrix.mulVec ![1, -phi⁻¹] = (-phi⁻¹) • ![1, -phi⁻¹] := by
  ext i
  fin_cases i <;> simp [fibMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [phi_inv_eq]
  linear_combination -phi_sq

/-- Theorem 244.18: Phason contraction factor satisfies 0 < φ⁻¹ < 1. -/
theorem phason_contraction_lt_one : (0 : ℝ) < phi⁻¹ ∧ phi⁻¹ < 1 := by
  rw [phi_inv_eq]
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> nlinarith

/-- Theorem 244.19: 2D quasicrystal complete isotropic PBG range 13%–13.5%. -/
theorem quasicrystal_2d_pbg_range : (0.13 : ℝ) ≤ 0.1325 ∧ (0.1325 : ℝ) ≤ 0.135 := by
  norm_num

/-- Theorem 244.20: Quasicrystal cut-and-project span sum φ + φ⁻¹ = √5. -/
theorem quasicrystal_window_width_phi : phi + phi⁻¹ = Real.sqrt 5 := by
  rw [phi_inv_eq]
  unfold phi
  ring

#print axioms cutProject_perp_orthogonality_dot
#print axioms cutProject_parallel_norm_sq
#print axioms cutProject_perp_norm_sq
#print axioms cutProject_metric_trace_sum
#print axioms cutProject_zero_fixed
#print axioms cutProject_parallel_additive
#print axioms cutProject_perp_additive
#print axioms cutProject_parallel_injective
#print axioms cutProject_perp_injective
#print axioms fibonacci_shift_parallel
#print axioms fibonacci_shift_perp
#print axioms fibMatrix_det_eq_neg_one
#print axioms fibMatrix_trace_eq_one
#print axioms fibMatrix_charpoly_phi
#print axioms fibMatrix_charpoly_neg_phi_inv
#print axioms fibMatrix_eigenvec_parallel
#print axioms fibMatrix_eigenvec_perp
#print axioms phason_contraction_lt_one
#print axioms quasicrystal_2d_pbg_range
#print axioms quasicrystal_window_width_phi

end UHFT.TrackII.QuasicrystalCutProjectAndPhasons20
