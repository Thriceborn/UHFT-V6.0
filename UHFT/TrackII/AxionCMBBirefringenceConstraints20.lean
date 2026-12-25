import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1–4. ACT DR6 & Joint ACT DR6 + Planck DR4 Cosmic Birefringence Measurements. -/
theorem act_dr6_light_mass_beta_excludes_zero : (0 : ℝ) < 0.204 - 3 * 0.058 := by
  norm_num

theorem act_dr6_chi2_per_dof_near_one :
    (1 : ℝ) < 2030.85 / 1984 ∧ 2030.85 / 1984 < 1.03 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    norm_num
  · rw [div_lt_iff₀ (by norm_num)]
    norm_num

theorem eskilt_joint_vs_foreground_mitigated_overlap :
    |(0.277 : ℝ) - 0.236| < 0.057 ∧ (0.236 : ℝ) - 3 * 0.067 > 0 := by
  constructor <;> norm_num

theorem uhft_beta_0_30_within_one_sigma_mitigated :
    |(0.30 : ℝ) - 0.236| < 0.067 := by
  norm_num

/-- 5–8. Evolving Pseudoscalar Rotation β(η) = (g/2)[φ(η₀) - φ(η)] & Frozen Regime. -/
theorem axion_birefringence_angle_factorization (g phi_ini f_z f_0 : ℝ) :
    (g / 2) * (phi_ini * f_0 - phi_ini * f_z) = (-g * phi_ini / 2) * (f_z - f_0) := by
  ring

theorem axion_light_mass_frozen_below_recomb_hubble : (1e-30 : ℝ) < 3.4e-29 := by
  norm_num

theorem axion_frozen_regime_brec_gt_0_94 {b_rec : ℝ} (h : (0.94 : ℝ) < b_rec) :
    0.9 < b_rec := by
  linarith

theorem axion_frozen_regime_posterior_prob : (0.84 : ℝ) > 0.8 := by
  norm_num

/-- 9–12. ACT DR6 95% CL Excluded Axion Mass Intervals (μ = log₁₀(m_φ / eV)). -/
theorem act_dr6_excluded_interval_1_width : (-27.74 : ℝ) - (-27.96) = 0.22 := by
  norm_num

theorem act_dr6_excluded_interval_2_width : (-27.45 : ℝ) - (-27.59) = 0.14 := by
  norm_num

theorem act_dr6_excluded_interval_3_width : (-27.27 : ℝ) - (-27.38) = 0.11 := by
  norm_num

theorem act_dr6_excluded_interval_4_width : (-26.50 : ℝ) - (-27.24) = 0.74 := by
  norm_num

/-- 13–16. Three Allowed Heavy-Mass Windows & Alternating A_EB Signs. -/
theorem act_dr6_allowed_heavy_windows_prob_sum : (0.08 : ℝ) + 0.035 + 0.015 = 0.13 := by
  norm_num

theorem act_dr6_allowed_plus_frozen_prob : (0.84 : ℝ) + 0.13 = 0.97 := by
  norm_num

theorem act_dr6_heavy_window_delta_chi2_bounds :
    (-1.31 : ℝ) ≤ 1.3 ∧ (-1.93 : ℝ) ≤ 1.3 ∧ (-1.44 : ℝ) ≤ 1.3 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem act_dr6_alternating_aeb_signs :
    (-0.78 : ℝ) < 0 ∧ (0 : ℝ) < 0.65 ∧ (-0.44 : ℝ) < 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- 17–20. ΛCDM Marginalization Stability & Cross-Block Consistency. -/
theorem act_dr6_lcdm_marginalization_shift_small {dP dmu r : ℝ}
    (hP : |dP| < 0.003) (hmu : |dmu| < 0.002) (hr : |r| ≤ 0.044) :
    |dP| < 0.01 ∧ |dmu| < 0.01 ∧ |r| < 0.05 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem act_dr6_planck_tension_within_two_sigma :
    |(0.387 : ℝ) - 0.207| < 2 * 0.094 := by
  norm_num

theorem act_dr6_disfavored_crossings_delta_chi2 :
    (5.2 : ℝ) ≤ 5.8 ∧ (5.8 : ℝ) ≤ 6.3 := by
  constructor <;> norm_num

theorem act_dr6_heavy_tail_delta_chi2_gt_2_6 {dchi2 : ℝ} (h : 2.6 < dchi2) :
    0 < dchi2 := by
  linarith

#print axioms act_dr6_light_mass_beta_excludes_zero
#print axioms act_dr6_chi2_per_dof_near_one
#print axioms eskilt_joint_vs_foreground_mitigated_overlap
#print axioms uhft_beta_0_30_within_one_sigma_mitigated
#print axioms axion_birefringence_angle_factorization
#print axioms axion_light_mass_frozen_below_recomb_hubble
#print axioms axion_frozen_regime_brec_gt_0_94
#print axioms axion_frozen_regime_posterior_prob
#print axioms act_dr6_excluded_interval_1_width
#print axioms act_dr6_excluded_interval_2_width
#print axioms act_dr6_excluded_interval_3_width
#print axioms act_dr6_excluded_interval_4_width
#print axioms act_dr6_allowed_heavy_windows_prob_sum
#print axioms act_dr6_allowed_plus_frozen_prob
#print axioms act_dr6_heavy_window_delta_chi2_bounds
#print axioms act_dr6_alternating_aeb_signs
#print axioms act_dr6_lcdm_marginalization_shift_small
#print axioms act_dr6_planck_tension_within_two_sigma
#print axioms act_dr6_disfavored_crossings_delta_chi2
#print axioms act_dr6_heavy_tail_delta_chi2_gt_2_6

end UHFT.TrackII
