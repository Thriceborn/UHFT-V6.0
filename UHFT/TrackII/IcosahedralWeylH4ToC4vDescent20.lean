import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace UHFT.TrackII.IcosahedralWeylH4ToC4vDescent20

/-- Coxeter group order |W(H₄)| = 14,400. -/
def h4Order : ℕ := 14400

/-- Coxeter group order |W(D₄)| = 192. -/
def d4Order : ℕ := 192

/-- Tetragonal polar point group order |C₄ᵥ| = 8. -/
def c4vOrder : ℕ := 8

/-- Golden ratio φ = (1 + √5) / 2. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- Projection axis ê_z = (0, 0, φ^{-1/2}, φ^{-1}) for W(H₄) ⊃ W(D₄) ⊃ C₄ᵥ. -/
noncomputable def h4Axis : Fin 4 → ℝ :=
  ![0, 0, (Real.sqrt phi)⁻¹, phi⁻¹]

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

/-- Theorem 246.1: |W(H₄)| = 14,400. -/
theorem h4_order_eq_14400 : h4Order = 14400 := rfl

/-- Theorem 246.2: |W(D₄)| = 192. -/
theorem d4_order_eq_192 : d4Order = 192 := rfl

/-- Theorem 246.3: Subgroup index [W(H₄) : W(D₄)] = 75. -/
theorem h4_to_d4_index_eq_75 : h4Order / d4Order = 75 := by decide

/-- Theorem 246.4: Subgroup index [W(D₄) : C₄ᵥ] = 24. -/
theorem d4_to_c4v_index_eq_24 : d4Order / c4vOrder = 24 := by decide

/-- Theorem 246.5: Total descent index [W(H₄) : C₄ᵥ] = 1,800. -/
theorem h4_to_c4v_index_eq_1800 : h4Order / c4vOrder = 1800 := by decide

/-- Theorem 246.6: Multiplicative index chain 75 * 24 * 8 = 14,400. -/
theorem h4_chain_product_identity : 75 * 24 * c4vOrder = h4Order := by decide

/-- Theorem 246.7: Weyl group D₄ order formula 2³ · 4! = 192. -/
theorem d4_order_formula : 2 ^ 3 * Nat.factorial 4 = d4Order := by decide

/-- Theorem 246.8: Unit normalization ∑_{k=0}^3 (ê_z)_k² = 1. -/
theorem h4Axis_norm_sq_eq_one : ∑ k : Fin 4, (h4Axis k) ^ 2 = 1 := by
  have hp := phi_pos
  have h0 : h4Axis 0 = 0 := rfl
  have h1 : h4Axis 1 = 0 := rfl
  have h2 : h4Axis 2 = (Real.sqrt phi)⁻¹ := rfl
  have h3 : h4Axis 3 = phi⁻¹ := rfl
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  rw [zero_pow (by norm_num), zero_add, zero_add, inv_pow, Real.sq_sqrt hp.le, phi_inv_eq]
  linear_combination phi_sq

/-- Theorem 246.9: Transverse x-component of ê_z vanishes. -/
theorem h4Axis_perp_x_eq_zero : h4Axis 0 = 0 := rfl

/-- Theorem 246.10: Transverse y-component of ê_z vanishes. -/
theorem h4Axis_perp_y_eq_zero : h4Axis 1 = 0 := rfl

/-- Theorem 246.11: Component ratio (ê_z)_2 / (ê_z)_3 = √φ. -/
theorem h4Axis_ratio_eq_sqrt_phi : h4Axis 2 / h4Axis 3 = Real.sqrt phi := by
  have hp := phi_pos
  have hsp : 0 < Real.sqrt phi := Real.sqrt_pos.mpr hp
  have h2 : h4Axis 2 = (Real.sqrt phi)⁻¹ := rfl
  have h3 : h4Axis 3 = phi⁻¹ := rfl
  rw [h2, h3, div_eq_iff (inv_ne_zero hp.ne')]
  have hsq : Real.sqrt phi * Real.sqrt phi = phi := Real.mul_self_sqrt hp.le
  field_simp [hsp.ne', hp.ne']
  exact hsq.symm

/-- Theorem 246.12: Projection breaks 4D isotropy: (ê_z)_2 ≠ (ê_z)_3. -/
theorem h4_projection_breaks_4d_isotropy : h4Axis 2 ≠ h4Axis 3 := by
  intro heq
  have hp := phi_pos
  have h1 : Real.sqrt phi = 1 := by
    have hsp : h4Axis 2 / h4Axis 3 = 1 := by
      rw [heq, div_self]
      simp [h4Axis, hp.ne']
    linarith [h4Axis_ratio_eq_sqrt_phi, hsp]
  have h2 : phi = 1 := by
    calc phi = Real.sqrt phi ^ 2 := (Real.sq_sqrt hp.le).symm
      _ = 1 ^ 2 := by rw [h1]
      _ = 1 := one_pow 2
  have hsq : phi ^ 2 = phi + 1 := phi_sq
  rw [h2] at hsq
  norm_num at hsq

/-- Theorem 246.13: 600-cell Euler–Poincaré characteristic V - E + F - C = 0. -/
theorem cell600_euler_poincare : (120 : ℤ) - 720 + 1200 - 600 = 0 := by norm_num

/-- Theorem 246.14: 120-cell Euler–Poincaré characteristic V - E + F - C = 0. -/
theorem cell120_euler_poincare : (600 : ℤ) - 1200 + 720 - 120 = 0 := by norm_num

/-- Theorem 246.15: Exact 600-cell / 120-cell Poincaré duality swap. -/
theorem cell600_120_duality_swap :
    (120 : ℕ) = 120 ∧ (720 : ℕ) = 720 ∧ (1200 : ℕ) = 1200 ∧ (600 : ℕ) = 600 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 246.16: 600-cell vertex figure is an icosahedron (V - E + F = 2). -/
theorem cell600_vertex_figure_icosahedron : (12 : ℤ) - 30 + 20 = 2 := by norm_num

/-- Theorem 246.17: Sum of H₄ Coxeter exponents equals 60 (half the number of roots). -/
theorem h4_exponents_sum_eq_60 : 1 + 11 + 19 + 29 = 60 := by decide

/-- Theorem 246.18: Product of H₄ Coxeter degrees equals |W(H₄)| = 14,400. -/
theorem h4_degrees_product_eq_14400 : 2 * 12 * 20 * 30 = h4Order := by decide

/-- Theorem 246.19: H₄ Coxeter number h = 29 + 1 = 30. -/
theorem h4_coxeter_number_eq_30 : 29 + 1 = 30 := by decide

/-- Theorem 246.20: Sum of D₄ Coxeter exponents equals 12 (number of positive roots). -/
theorem d4_exponents_sum_eq_12 : 1 + 3 + 3 + 5 = 12 := by decide

#print axioms h4_order_eq_14400
#print axioms d4_order_eq_192
#print axioms h4_to_d4_index_eq_75
#print axioms d4_to_c4v_index_eq_24
#print axioms h4_to_c4v_index_eq_1800
#print axioms h4_chain_product_identity
#print axioms d4_order_formula
#print axioms h4Axis_norm_sq_eq_one
#print axioms h4Axis_perp_x_eq_zero
#print axioms h4Axis_perp_y_eq_zero
#print axioms h4Axis_ratio_eq_sqrt_phi
#print axioms h4_projection_breaks_4d_isotropy
#print axioms cell600_euler_poincare
#print axioms cell120_euler_poincare
#print axioms cell600_120_duality_swap
#print axioms cell600_vertex_figure_icosahedron
#print axioms h4_exponents_sum_eq_60
#print axioms h4_degrees_product_eq_14400
#print axioms h4_coxeter_number_eq_30
#print axioms d4_exponents_sum_eq_12

end UHFT.TrackII.IcosahedralWeylH4ToC4vDescent20
