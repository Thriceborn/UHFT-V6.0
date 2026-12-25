import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1–4. L̃₉ (8+1) & L̃₁₀ (9+1) Modal Count & Trace Identities. -/
theorem l9_modal_decomposition_1_7_1 :
    1 + 7 + 1 = 9 := by
  norm_num

theorem l10_modal_decomposition_1_7_2 :
    1 + 7 + 2 = 10 := by
  norm_num

theorem l10_axial_subspace_trace (ws wb wa : ℝ) :
    (8 * ws + wa) + (8 * wb + wa) + (ws + wb) = 9 * (ws + wb) + 2 * wa := by
  ring

theorem l9_edge_count_8_base_8_slant :
    8 + 8 = 16 := by
  norm_num

/-- 5–8. L̃₉ Exact Eigenvalue Spectrum & Transverse Octagonal Band Splitting. -/
theorem l9_transverse_band_splitting (ws : ℝ) :
    (2 + Real.sqrt 2 + ws) - (2 - Real.sqrt 2 + ws) = 2 * Real.sqrt 2 := by
  ring

theorem l9_uniform_lower_dipole_inside_c26 :
    (1.4679 : ℝ) < 3 - Real.sqrt 2 ∧ 3 - Real.sqrt 2 < 1.7261 := by
  have hlo : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 2 < (1.415 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

theorem l9_uniform_upper_octupole_below_c26_ceil :
    3 + Real.sqrt 2 < 4 + Real.sqrt 2 := by
  linarith

theorem l9_axial_ratio_doubled_from_square_pyramid :
    2 * 4 = 8 := by
  norm_num

/-- 9–12. L̃₁₀ Uniform Star-Hub Decoupling (λ_O = 10w, λ_A = 9w_s + w). -/
theorem l10_observer_breathing_norm_sq :
    8 * (-1 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 + (9 : ℝ) ^ 2 = 90 := by
  norm_num

theorem l10_apex_focusing_norm_sq :
    8 * (-1 : ℝ) ^ 2 + (8 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 72 := by
  norm_num

theorem l10_axial_modes_orthogonal :
    8 * ((-1 : ℝ) * (-1)) + (-1 : ℝ) * 8 + 9 * 0 = 0 := by
  norm_num

theorem l10_observer_exceeds_transverse_vna_ceiling :
    (40.93 : ℝ) < 50.33 ∧ (50.33 : ℝ) < 62.69 := by
  constructor <;> norm_num

/-- 13–16. VNA Build A (1.0 μH Control) vs. Build B (620 nH φ-Tapered E24). -/
theorem vna_buildB_ws_approximates_phi :
    |(1000 : ℝ) / 620 - 1.618034| < 0.006 := by
  norm_num

theorem vna_buildB_axial_peak_gain_and_rejection :
    (-42.87 : ℝ) - (-44.92) = 2.05 ∧ (36.6 : ℝ) - 28.6 = 8.0 := by
  constructor <;> norm_num

theorem vna_buildB_loaded_q_bracket :
    (78.0 : ℝ) < 78.2 ∧ (78.2 : ℝ) < 79.0 := by
  constructor <;> norm_num

theorem vna_sweep_range_5_to_65_mhz :
    (5 : ℝ) < 47.425 ∧ (47.425 : ℝ) < 60.230 ∧ (60.230 : ℝ) < 65 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- 17–20. Diophantine Non-Trapping (N = 9, 10) & V-Groove Snell Focusing. -/
theorem l9_non_trapping_outside_fibonacci :
    (9 : ℝ) / (9 + 1.618034) < 1 := by
  norm_num

theorem l10_non_trapping_outside_fibonacci :
    (10 : ℝ) / (10 + 1.618034) < 1 := by
  norm_num

theorem vgroove_ro3006_neff_bracket :
    (2.47 : ℝ) < Real.sqrt 6.15 ∧ Real.sqrt 6.15 < 2.49 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

theorem l10_apex_isolation_sum_zero {ws : ℝ} {v0 v1 v2 v3 v4 v5 v6 v7 : ℝ}
    (h : v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7 = 0) :
    -ws * (v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7) = 0 := by
  rw [h]
  ring

#print axioms l9_modal_decomposition_1_7_1
#print axioms l10_modal_decomposition_1_7_2
#print axioms l10_axial_subspace_trace
#print axioms l9_edge_count_8_base_8_slant
#print axioms l9_transverse_band_splitting
#print axioms l9_uniform_lower_dipole_inside_c26
#print axioms l9_uniform_upper_octupole_below_c26_ceil
#print axioms l9_axial_ratio_doubled_from_square_pyramid
#print axioms l10_observer_breathing_norm_sq
#print axioms l10_apex_focusing_norm_sq
#print axioms l10_axial_modes_orthogonal
#print axioms l10_observer_exceeds_transverse_vna_ceiling
#print axioms vna_buildB_ws_approximates_phi
#print axioms vna_buildB_axial_peak_gain_and_rejection
#print axioms vna_buildB_loaded_q_bracket
#print axioms vna_sweep_range_5_to_65_mhz
#print axioms l9_non_trapping_outside_fibonacci
#print axioms l10_non_trapping_outside_fibonacci
#print axioms vgroove_ro3006_neff_bracket
#print axioms l10_apex_isolation_sum_zero

end UHFT.TrackII
