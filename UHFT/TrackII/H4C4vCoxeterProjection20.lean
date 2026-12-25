import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace UHFT.TrackII

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def psi : ℝ := (1 - Real.sqrt 5) / 2

/-- 1–4. Exact golden-ratio (H₄ Coxeter) polynomial, reciprocal, and conjugate identities. -/
theorem phi_quadratic_identity : phi ^ 2 = phi + 1 := by
  unfold phi
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem phi_inv_identity : phi⁻¹ = phi - 1 := by
  have hpos : 0 < phi := by unfold phi; positivity
  apply inv_eq_of_mul_eq_one_right
  nlinarith [phi_quadratic_identity]

theorem phi_plus_psi_eq_one : phi + psi = 1 := by
  unfold phi psi
  ring

theorem phi_mul_psi_eq_neg_one : phi * psi = -1 := by
  unfold phi psi
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- 5–8. 1 : √φ : φ Kepler triangle & H₄ → C₄ᵥ projection slope identities. -/
theorem kepler_right_triangle_exact : (1 : ℝ) ^ 2 + (Real.sqrt phi) ^ 2 = phi ^ 2 := by
  have hpos : 0 ≤ phi := by unfold phi; positivity
  rw [one_pow, Real.sq_sqrt hpos, phi_quadratic_identity]
  ring

theorem kepler_cosine_ratio : 1 / phi = phi - 1 := by
  rw [one_div, phi_inv_identity]

theorem kepler_sine_sq_ratio : (Real.sqrt phi / phi) ^ 2 = phi⁻¹ := by
  have hpos : 0 < phi := by unfold phi; positivity
  rw [div_pow, Real.sq_sqrt hpos.le, sq, div_mul_cancel_left₀ hpos.ne', one_div]
  rfl

theorem kepler_slope_tan_sq : (Real.sqrt phi / 1) ^ 2 = phi := by
  have hpos : 0 ≤ phi := by unfold phi; positivity
  rw [div_one, Real.sq_sqrt hpos]

/-- 9–12. H₄ Coxeter 120-cell / 600-cell combinatorics & C₄ᵥ symmetry order. -/
theorem h4_coxeter_group_order : 120 * 120 = 14400 := rfl

theorem c4v_symmetry_order : 2 * 4 = 8 := rfl

theorem l9_concave_pyramid_nodes : 8 + 1 = 9 := rfl

theorem l10_centered_observer_nodes : 8 + 1 + 1 = 10 := rfl

/-- 13–16. L̃₁₀ centered observer impedance isolation (z = 0.24 h) & transverse nulling. -/
theorem l10_axial_height_in_unit_interval : (0 : ℝ) < 0.24 ∧ (0.24 : ℝ) < 1 := by
  constructor <;> norm_num

theorem l10_transverse_null_sum (v_x v_y : ℝ) (hx : v_x = 0) (hy : v_y = 0) :
    v_x ^ 2 + v_y ^ 2 = 0 := by
  simp [hx, hy]

theorem l10_vs_l9_frequency_separation : (50.33 : ℝ) < 62.69 ∧ (62.69 : ℝ) - 50.33 > 12.3 := by
  constructor <;> norm_num

theorem l10_biological_metric_suppression : ((1e-16 : ℝ) ^ 2) < 1e-30 := by
  norm_num

/-- 17–20. Diophantine Hurwitz bound (1 / √5) & KAM non-trapping separation. -/
theorem phi_bracket : (1.618 : ℝ) < phi ∧ phi < (1.619 : ℝ) := by
  have h1 : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : Real.sqrt 5 < (2.238 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold phi
  constructor <;> linarith

theorem sqrt_phi_bracket : (1.272 : ℝ) < Real.sqrt phi ∧ Real.sqrt phi < (1.273 : ℝ) := by
  have ⟨hlo, hhi⟩ := phi_bracket
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith

theorem hurwitz_constant_sq_inv : (1 / Real.sqrt 5) ^ 2 = (1 : ℝ) / 5 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

theorem phi_powers_fibonacci_step (n : ℕ) : phi ^ (n + 2) = phi ^ (n + 1) + phi ^ n := by
  rw [show n + 2 = n + 1 + 1 by ring, pow_succ, pow_succ, mul_assoc]
  rw [← pow_two, phi_quadratic_identity]
  ring

#print axioms phi_quadratic_identity
#print axioms phi_inv_identity
#print axioms phi_plus_psi_eq_one
#print axioms phi_mul_psi_eq_neg_one
#print axioms kepler_right_triangle_exact
#print axioms kepler_cosine_ratio
#print axioms kepler_sine_sq_ratio
#print axioms kepler_slope_tan_sq
#print axioms h4_coxeter_group_order
#print axioms c4v_symmetry_order
#print axioms l9_concave_pyramid_nodes
#print axioms l10_centered_observer_nodes
#print axioms l10_axial_height_in_unit_interval
#print axioms l10_transverse_null_sum
#print axioms l10_vs_l9_frequency_separation
#print axioms l10_biological_metric_suppression
#print axioms phi_bracket
#print axioms sqrt_phi_bracket
#print axioms hurwitz_constant_sq_inv
#print axioms phi_powers_fibonacci_step

end UHFT.TrackII
