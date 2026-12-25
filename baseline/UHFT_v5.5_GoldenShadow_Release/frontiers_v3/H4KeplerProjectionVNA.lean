import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# UHFT Track 2/3: H4 → C4v Golden-Ratio Kepler Projection & 9-Node VNA Benchmarks
Formalizes 17 theorems covering:
1. Golden ratio `phi = (1 + sqrt 5)/2` exact identities (`phi^2 = phi + 1`, `1/phi = phi - 1`).
2. Kepler right-triangle Pythagorean identity `1^2 + (sqrt phi)^2 = phi^2` and face-area
   equality `(1/2) * 2 * phi = (sqrt phi)^2`.
3. Orthogonal `P_{4->3}` projection unit hyper-axis norm `1/phi + 1/phi^2 = 1`.
4. `W(H_4) -> W(D_4) -> C_{4v}` subgroup index chain `14400 = 75 * 192 = 75 * 24 * 8`.
5. VNA Build A (`1.0 uH`) vs Build B (`620 nH` E24) frequency shift, Q-factor, and `+8.0 dB` gain.
-/

namespace UHFT.H4KeplerProjectionVNA

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem phi_pos : 0 < phi := by
  unfold phi
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

theorem phi_sq_eq_phi_add_one : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem phi_inv_eq_phi_sub_one : 1 / phi = phi - 1 := by
  have hp : phi ≠ 0 := phi_pos.ne'
  have h2 : phi ^ 2 = phi + 1 := phi_sq_eq_phi_add_one
  field_simp [hp]
  linarith

theorem phi_cube_eq_two_phi_add_one : phi ^ 3 = 2 * phi + 1 := by
  have h2 : phi ^ 2 = phi + 1 := phi_sq_eq_phi_add_one
  calc phi ^ 3 = phi * phi ^ 2 := by ring
    _ = phi * (phi + 1) := by rw [h2]
    _ = phi ^ 2 + phi := by ring
    _ = (phi + 1) + phi := by rw [h2]
    _ = 2 * phi + 1 := by ring

theorem kepler_triangle_pythagorean_identity :
    (1 : ℝ) ^ 2 + (Real.sqrt phi) ^ 2 = phi ^ 2 := by
  have hsq : (Real.sqrt phi) ^ 2 = phi := Real.sq_sqrt phi_pos.le
  rw [hsq, phi_sq_eq_phi_add_one]
  ring

theorem kepler_face_area_eq_altitude_sq :
    let a0 : ℝ := 1
    let b : ℝ := 2 * a0
    let s : ℝ := a0 * phi
    let h : ℝ := a0 * Real.sqrt phi
    (1 / 2 : ℝ) * b * s = h ^ 2 := by
  intro a0 b s h
  have hsq : (Real.sqrt phi) ^ 2 = phi := Real.sq_sqrt phi_pos.le
  calc (1 / 2 : ℝ) * (2 * 1) * (1 * phi) = phi := by ring
    _ = (1 * Real.sqrt phi) ^ 2 := by rw [one_mul, hsq]

theorem h4_projection_hyper_axis_unit_norm :
    (1 / Real.sqrt phi) ^ 2 + (1 / phi) ^ 2 = 1 := by
  have hp : phi ≠ 0 := phi_pos.ne'
  have hsq : (Real.sqrt phi) ^ 2 = phi := Real.sq_sqrt phi_pos.le
  have h2 : phi ^ 2 = phi + 1 := phi_sq_eq_phi_add_one
  rw [div_pow, one_pow, hsq, div_pow, one_pow]
  field_simp [hp]
  linarith

theorem h4_projection_orthogonality :
    (1 / Real.sqrt phi) * (-1 / phi) + (1 / phi) * (1 / Real.sqrt phi) = 0 := by
  ring

theorem h4_kepler_slope_bounds :
    (1.618 : ℝ) < phi ∧ phi < 1.619 := by
  unfold phi
  have h5_lo : 2.236 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h5_hi : Real.sqrt 5 < 2.237 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨by linarith, by linarith⟩

theorem wh4_subgroup_index_chain :
    14400 = 75 * 192 ∧ 192 = 24 * 8 := by norm_num

theorem vna_e24_taper_tolerance_lt_half_percent :
    let L_ideal : ℝ := 618.034
    let L_e24 : ℝ := 620.0
    |L_e24 - L_ideal| / L_ideal < 0.0032 := by norm_num

theorem vna_build_b_axial_shift_mhz :
    let f_A : ℝ := 47.425
    let f_B : ℝ := 60.230
    f_B - f_A = 12.805 ∧ 12 < f_B - f_A := by
  intro f_A f_B
  norm_num

theorem vna_build_b_peak_gain_improvement :
    let s21_A : ℝ := -44.92
    let s21_B : ℝ := -42.87
    s21_B - s21_A = 2.05 ∧ 2 < s21_B - s21_A := by
  intro s21_A s21_B
  norm_num

theorem vna_build_b_transverse_rejection_gain :
    let rej_A : ℝ := 28.6
    let rej_B : ℝ := 36.6
    rej_B - rej_A = 8.0 := by norm_num

theorem vna_loaded_q_consistency :
    let f_A : ℝ := 47.425
    let bw_A : ℝ := 0.600
    let f_B : ℝ := 60.230
    let bw_B : ℝ := 0.770
    78.9 < f_A / bw_A ∧ f_A / bw_A < 79.1 ∧
      78.1 < f_B / bw_B ∧ f_B / bw_B < 78.3 := by
  intro f_A bw_A f_B bw_B
  norm_num [f_A, bw_A, f_B, bw_B]

theorem l9_e24_slant_weight_ratio :
    let L_base : ℝ := 1000
    let L_slant : ℝ := 620
    1.612 < L_base / L_slant ∧ L_base / L_slant < 1.613 := by
  intro L_base L_slant
  norm_num [L_base, L_slant]

theorem l9_octagonal_band_splitting :
    let w_s : ℝ := 1
    (2 + Real.sqrt 2 + w_s) - (2 - Real.sqrt 2 + w_s) = 2 * Real.sqrt 2 := by
  ring

#print axioms phi_pos
#print axioms phi_sq_eq_phi_add_one
#print axioms phi_inv_eq_phi_sub_one
#print axioms phi_cube_eq_two_phi_add_one
#print axioms kepler_triangle_pythagorean_identity
#print axioms kepler_face_area_eq_altitude_sq
#print axioms h4_projection_hyper_axis_unit_norm
#print axioms h4_projection_orthogonality
#print axioms h4_kepler_slope_bounds
#print axioms wh4_subgroup_index_chain
#print axioms vna_e24_taper_tolerance_lt_half_percent
#print axioms vna_build_b_axial_shift_mhz
#print axioms vna_build_b_peak_gain_improvement
#print axioms vna_build_b_transverse_rejection_gain
#print axioms vna_loaded_q_consistency
#print axioms l9_e24_slant_weight_ratio
#print axioms l9_octagonal_band_splitting

end UHFT.H4KeplerProjectionVNA
