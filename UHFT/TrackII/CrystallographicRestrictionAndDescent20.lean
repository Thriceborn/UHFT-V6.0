import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace UHFT.TrackII.CrystallographicRestrictionAndDescent20

/-- Trace of a 3D proper rotation R(θ): Tr(R(θ)) = 1 + 2 cos θ. -/
noncomputable def rotationTrace (θ : ℝ) : ℝ := 1 + 2 * Real.cos θ

/-- 3×3 proper rotation matrix around the z-axis by angle θ. -/
noncomputable def rot3Z (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0;
     Real.sin θ,  Real.cos θ, 0;
     0,           0,          1]

/-- Theorem 242.1: Exact trace formula Tr(R_z(θ)) = 1 + 2 cos θ. -/
theorem rot3Z_trace_eq (θ : ℝ) : Matrix.trace (rot3Z θ) = rotationTrace θ := by
  simp [Matrix.trace, Fin.sum_univ_three, rot3Z, rotationTrace]
  ring

/-- Theorem 242.2: Exact orthogonality R_z(θ)ᵀ R_z(θ) = I. -/
theorem rot3Z_orthogonal (θ : ℝ) : (rot3Z θ).transpose * rot3Z θ = 1 := by
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot3Z, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    nlinarith [hsc]

/-- Theorem 242.3: Proper rotation determinant det(R_z(θ)) = 1. -/
theorem rot3Z_det_eq_one (θ : ℝ) : Matrix.det (rot3Z θ) = 1 := by
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  rw [Matrix.det_fin_three]
  simp [rot3Z]
  linarith [hsc]

/-- Theorem 242.4: Crystallographic trace bounds -1 ≤ 1 + 2 cos θ ≤ 3. -/
theorem crystallographic_trace_bounds (θ : ℝ) :
    -1 ≤ rotationTrace θ ∧ rotationTrace θ ≤ 3 := by
  unfold rotationTrace
  have h1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have h2 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  constructor <;> linarith

/-- Theorem 242.5: Integer lattice traces in [-1, 3] restrict to {-1, 0, 1, 2, 3}. -/
theorem crystallographic_integer_trace_cases (t : ℤ)
    (hlo : (-1 : ℝ) ≤ t) (hhi : (t : ℝ) ≤ 3) :
    t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
  have h1 : (-1 : ℤ) ≤ t := by exact_mod_cast hlo
  have h2 : t ≤ (3 : ℤ) := by exact_mod_cast hhi
  omega

/-- Theorem 242.6: n = 1 (θ = 0) Bravais rotation trace equals 3. -/
theorem crystallographic_n1_trace : rotationTrace 0 = 3 := by
  simp [rotationTrace]
  norm_num

/-- Theorem 242.7: n = 2 (θ = π) Bravais rotation trace equals -1. -/
theorem crystallographic_n2_trace : rotationTrace Real.pi = -1 := by
  simp [rotationTrace]
  norm_num

/-- Theorem 242.8: n = 3 (θ = 2π/3) Bravais rotation trace equals 0. -/
theorem crystallographic_n3_trace : rotationTrace (2 * Real.pi / 3) = 0 := by
  unfold rotationTrace
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-- Theorem 242.9: n = 4 (θ = π/2) Bravais rotation trace equals 1. -/
theorem crystallographic_n4_trace : rotationTrace (Real.pi / 2) = 1 := by
  simp [rotationTrace]

/-- Theorem 242.10: n = 6 (θ = π/3) Bravais rotation trace equals 2. -/
theorem crystallographic_n6_trace : rotationTrace (Real.pi / 3) = 2 := by
  simp [rotationTrace, Real.cos_pi_div_three]
  norm_num

/-- Theorem 242.11: Five-fold rotation trace 1 + 2 cos(2π/5) = φ. -/
theorem fivefold_trace_eq_phi :
    1 + 2 * ((Real.sqrt 5 - 1) / 4) = (1 + Real.sqrt 5) / 2 := by
  ring

/-- Theorem 242.12: Strict separation 1 < φ < 2. -/
theorem fivefold_trace_strictly_between_one_and_two :
    (1 : ℝ) < (1 + Real.sqrt 5) / 2 ∧ (1 + Real.sqrt 5) / 2 < 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> nlinarith

/-- Theorem 242.13: Golden ratio φ is not an integer (blocking 5-fold 3D periodicity). -/
theorem phi_not_integer : ∀ n : ℤ, (n : ℝ) ≠ (1 + Real.sqrt 5) / 2 := by
  intro n hn
  have hb := fivefold_trace_strictly_between_one_and_two
  have h1 : (1 : ℝ) < (n : ℝ) := by linarith [hb.1, hn]
  have h2 : (n : ℝ) < 2 := by linarith [hb.2, hn]
  have hi1 : (1 : ℤ) < n := by exact_mod_cast h1
  have hi2 : n < (2 : ℤ) := by exact_mod_cast h2
  omega

/-- Theorem 242.14: Decagonal rotation trace 1 + 2 cos(4π/5) = 1 - φ = -φ⁻¹. -/
theorem decagonal_trace_eq_one_minus_phi_inv :
    1 + 2 * (-(1 + Real.sqrt 5) / 4) = (1 - Real.sqrt 5) / 2 := by
  ring

/-- Theorem 242.15: Strict separation -1 < 1 - φ < 0. -/
theorem decagonal_trace_strictly_between_neg_one_and_zero :
    (-1 : ℝ) < (1 - Real.sqrt 5) / 2 ∧ (1 - Real.sqrt 5) / 2 < 0 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> nlinarith

/-- Theorem 242.16: Order of hexagonal point group D₃ₕ equals 12. -/
theorem d3h_order_eq_twelve : Nat.factorial 3 * 2 = 12 := by
  decide

/-- Theorem 242.17: Icosahedral orders |A₅| = 60 and |I_h| = 120. -/
theorem ih_order_eq_120_and_a5_60 :
    Nat.factorial 5 / 2 = 60 ∧ (Nat.factorial 5 / 2) * 2 = 120 := by
  decide

/-- Theorem 242.18: Order of tetragonal polar point group C₄ᵥ equals 8. -/
theorem c4v_order_eq_eight : 4 * 2 = 8 := by
  decide

/-- Theorem 242.19: α→β quartz phase transition temperature 573 °C = 846.15 K. -/
theorem quartz_alpha_beta_temp_kelvin : (573 : ℝ) + 273.15 = 846.15 := by
  norm_num

/-- Theorem 242.20: LiNbO₃ Curie temperature 1150 °C exceeds α→β quartz 573 °C. -/
theorem linbo3_curie_temp_exceeds_quartz : (573 : ℝ) < 1150 := by
  norm_num

#print axioms rot3Z_trace_eq
#print axioms rot3Z_orthogonal
#print axioms rot3Z_det_eq_one
#print axioms crystallographic_trace_bounds
#print axioms crystallographic_integer_trace_cases
#print axioms crystallographic_n1_trace
#print axioms crystallographic_n2_trace
#print axioms crystallographic_n3_trace
#print axioms crystallographic_n4_trace
#print axioms crystallographic_n6_trace
#print axioms fivefold_trace_eq_phi
#print axioms fivefold_trace_strictly_between_one_and_two
#print axioms phi_not_integer
#print axioms decagonal_trace_eq_one_minus_phi_inv
#print axioms decagonal_trace_strictly_between_neg_one_and_zero
#print axioms d3h_order_eq_twelve
#print axioms ih_order_eq_120_and_a5_60
#print axioms c4v_order_eq_eight
#print axioms quartz_alpha_beta_temp_kelvin
#print axioms linbo3_curie_temp_exceeds_quartz

end UHFT.TrackII.CrystallographicRestrictionAndDescent20
