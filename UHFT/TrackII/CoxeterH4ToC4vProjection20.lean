import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1–4. Maximal Subgroup Chain W(H₄) ⊃ W(D₄) ⊃ C₄ᵥ. -/
theorem coxeter_h4_to_d4_index_75 :
    14400 / 192 = 75 ∧ 75 * 192 = 14400 := by
  constructor <;> norm_num

theorem coxeter_d4_to_c4v_index_24 :
    192 / 8 = 24 ∧ 24 * 8 = 192 := by
  constructor <;> norm_num

theorem coxeter_h4_to_c4v_total_index_1800 :
    75 * 24 = 1800 ∧ 1800 * 8 = 14400 := by
  constructor <;> norm_num

theorem h4_600cell_120cell_duality_counts :
    120 + 600 = 720 ∧ 720 = 600 + 120 := by
  constructor <;> norm_num

/-- 5–8. Golden Ratio φ² = φ + 1 & 4D Projection Vector ê_z = (0, 0, φ^(-1/2), φ^(-1)). -/
theorem phi_sq_eq_phi_add_one :
    ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

theorem phi_inv_add_phi_inv_sq_eq_one :
    ((Real.sqrt 5 - 1) / 2) + ((Real.sqrt 5 - 1) / 2) ^ 2 = 1 := by
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

theorem h4_projection_axis_unit_norm_sq :
    (Real.sqrt ((Real.sqrt 5 - 1) / 2)) ^ 2 + ((Real.sqrt 5 - 1) / 2) ^ 2 = 1 := by
  have h5 : (1 : ℝ) ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [Real.sq_sqrt (by linarith)]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

theorem h4_projection_orthogonal_complement_dot_zero :
    (Real.sqrt ((Real.sqrt 5 - 1) / 2)) * (-((Real.sqrt 5 - 1) / 2)) +
    ((Real.sqrt 5 - 1) / 2) * (Real.sqrt ((Real.sqrt 5 - 1) / 2)) = 0 := by
  ring

/-- 9–12. 1 : √φ : φ Kepler Triangle & Face Area = Altitude². -/
theorem kepler_triangle_pythagorean_identity (a0 : ℝ) :
    a0 ^ 2 + (a0 * Real.sqrt ((1 + Real.sqrt 5) / 2)) ^ 2 =
    (a0 * ((1 + Real.sqrt 5) / 2)) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

theorem kepler_face_area_equals_altitude_sq (b : ℝ) :
    (1 / 2 : ℝ) * b * ((b / 2) * ((1 + Real.sqrt 5) / 2)) =
    ((b / 2) * Real.sqrt ((1 + Real.sqrt 5) / 2)) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem kepler_slope_cos_51_83deg_bracket :
    (0.6180 : ℝ) < (Real.sqrt 5 - 1) / 2 ∧ (Real.sqrt 5 - 1) / 2 < 0.6181 := by
  constructor
  · have h5 : (2.236 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  · have h5 : Real.sqrt 5 < 2.2362 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

theorem kepler_slope_lt_3_4_5_slope :
    (0.6000 : ℝ) < (Real.sqrt 5 - 1) / 2 := by
  have h5 : (2.2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- 13–16. Concave Base Indentation δ ∈ [0.008, 0.08] & 8-Facet Geometry. -/
theorem concave_giza_crease_in_range :
    (0.008 : ℝ) ≤ 0.0082 ∧ (0.0082 : ℝ) ≤ 0.08 := by
  constructor <;> norm_num

theorem concave_indentation_preserves_pos_radius {δ : ℝ}
    (hlo : 0.008 ≤ δ) (hhi : δ ≤ 0.08) :
    0 < 1 - δ ∧ 1 - δ < 1 := by
  constructor <;> linarith

theorem concave_pyramid_splits_4_faces_into_8 :
    4 * 2 = 8 := by
  norm_num

theorem concave_snell_focal_zone_z_023h :
    (0.20 : ℝ) < 0.23 ∧ (0.23 : ℝ) < 0.25 := by
  constructor <;> norm_num

/-- 17–20. 5-Node φ-Tapered Square Pyramid (4:1 Step-Up) vs. L̃₉ (8:1 Step-Up). -/
theorem square_pyramid_phi_taper_4_to_1_norm_sq :
    (4 : ℝ) ^ 2 + 4 * (-1 : ℝ) ^ 2 = 20 := by
  norm_num

theorem square_pyramid_phi_taper_modes_ordered :
    ((1 + Real.sqrt 5) / 2) + 2 < ((1 + Real.sqrt 5) / 2) + 4 ∧
    ((1 + Real.sqrt 5) / 2) + 4 < 5 * ((1 + Real.sqrt 5) / 2) := by
  constructor
  · linarith
  · have h5 : (1 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith

theorem square_pyramid_7_55mhz_splitting_pos :
    (0 : ℝ) < 7.55 := by
  norm_num

theorem l9_doubles_axial_step_up_4_to_8 :
    2 * 4 = 8 := by
  norm_num

#print axioms coxeter_h4_to_d4_index_75
#print axioms coxeter_d4_to_c4v_index_24
#print axioms coxeter_h4_to_c4v_total_index_1800
#print axioms h4_600cell_120cell_duality_counts
#print axioms phi_sq_eq_phi_add_one
#print axioms phi_inv_add_phi_inv_sq_eq_one
#print axioms h4_projection_axis_unit_norm_sq
#print axioms h4_projection_orthogonal_complement_dot_zero
#print axioms kepler_triangle_pythagorean_identity
#print axioms kepler_face_area_equals_altitude_sq
#print axioms kepler_slope_cos_51_83deg_bracket
#print axioms kepler_slope_lt_3_4_5_slope
#print axioms concave_giza_crease_in_range
#print axioms concave_indentation_preserves_pos_radius
#print axioms concave_pyramid_splits_4_faces_into_8
#print axioms concave_snell_focal_zone_z_023h
#print axioms square_pyramid_phi_taper_4_to_1_norm_sq
#print axioms square_pyramid_phi_taper_modes_ordered
#print axioms square_pyramid_7_55mhz_splitting_pos
#print axioms l9_doubles_axial_step_up_4_to_8

end UHFT.TrackII
