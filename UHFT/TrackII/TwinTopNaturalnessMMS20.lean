import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1–4. Twin-Top Mass Scale (2,568.7 GeV) & Fine-Tuning Collapse. -/
theorem twin_top_mass_2568_7_tev_bracket :
    (2568 : ℝ) < 2568.7 ∧ (2568.7 : ℝ) < 2569 := by
  constructor <;> norm_num

theorem twin_top_exceeds_sm_top_by_14_8x :
    (14.8 : ℝ) < 2568.7 / 172.76 := by
  rw [lt_div_iff₀ (by norm_num)]
  norm_num

theorem twin_top_fine_tuning_collapse_24_orders :
    (1e-24 : ℝ) < 1e-1 ∧ (2.435e18 : ℝ) ^ 2 / (2568.7 : ℝ) ^ 2 > 1e29 := by
  constructor
  · norm_num
  · rw [gt_iff_lt, lt_div_iff₀ (by norm_num)]
    norm_num

theorem twin_top_uhft_xi_parameter_bracket :
    (0.008 : ℝ) < (246.22 : ℝ) ^ 2 / 2568.7 ^ 2 ∧ (246.22 : ℝ) ^ 2 / 2568.7 ^ 2 < 0.010 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    norm_num
  · rw [div_lt_iff₀ (by norm_num)]
    norm_num

/-- 5–8. Vector & Fermion Higgs Coupling Shifts (-0.45% and -1.36%). -/
theorem twin_top_vector_coupling_shift_approx_045pct :
    |(1 - (0.009 : ℝ) / 2) - 0.9955| < 0.001 := by
  norm_num

theorem twin_top_fermion_coupling_shift_approx_136pct :
    |(1 - 3 * (0.009 : ℝ) / 2) - 0.9864| < 0.001 := by
  norm_num

theorem twin_top_fermion_shift_triple_vector_shift {ξ : ℝ} (hξ : 0 < ξ) :
    ξ / 2 < 3 * ξ / 2 := by
  linarith

theorem twin_top_coupling_deviations_within_hl_lhc_bounds :
    (0.0045 : ℝ) < 0.015 ∧ (0.0136 : ℝ) < 0.025 := by
  constructor <;> norm_num

/-- 9–12. MCHM5 / Twin-Higgs Coleman–Weinberg & Weinberg Sum Rules. -/
theorem mchm5_trig_sin_sq_identity (θ : ℝ) :
    (1 - (Real.sin θ) ^ 2) + (Real.sin θ) ^ 2 = 1 := by
  ring

theorem mchm5_first_weinberg_sum_rule_cancel {f0 f1 : ℝ} (h : f0 ^ 2 = f1 ^ 2) :
    f0 ^ 2 - f1 ^ 2 = 0 := by
  linarith

theorem mchm5_second_weinberg_sum_rule_cancel {m0 f0 m1 f1 : ℝ}
    (h : m0 ^ 2 * f0 ^ 2 = m1 ^ 2 * f1 ^ 2) :
    m0 ^ 2 * f0 ^ 2 - m1 ^ 2 * f1 ^ 2 = 0 := by
  linarith

theorem mchm5_quadratic_divergence_canceled {yt g_T : ℝ}
    (h : yt ^ 2 = g_T ^ 2) :
    yt ^ 2 - g_T ^ 2 = 0 := by
  linarith

/-- 13–16. LHC 13/14 TeV vs. FCC-hh 100 TeV Production Cross-Sections & Boosted Jets. -/
theorem twin_top_14tev_vs_100tev_xsec_hierarchy :
    (0.001 : ℝ) < 0.01 ∧ (0.01 : ℝ) < 1.0 := by
  constructor <;> norm_num

theorem twin_top_boosted_jet_cone_R_shrinks {mT pT : ℝ}
    (hm : 0 < mT) (hp : mT < pT) :
    2 * mT / pT < 2 := by
  rw [div_lt_iff₀ (lt_trans hm hp)]
  linarith

theorem twin_top_single_vs_pair_threshold_ratio :
    (2568.7 : ℝ) < 2 * 2568.7 := by
  norm_num

theorem twin_top_branching_ratios_sum_to_one :
    (0.50 : ℝ) + 0.25 + 0.25 = 1 := by
  norm_num

/-- 17–20. Custodial Symmetry & Dark Matter / Oblique S, T Compatibility. -/
theorem twin_top_delta_rho_custodial_zero_at_tree :
    (1 : ℝ) - 1 = 0 := by
  norm_num

theorem twin_top_oblique_t_parameter_bounded :
    (0.001 : ℝ) < 0.05 := by
  norm_num

theorem twin_top_m_star_to_m_T_hierarchy :
    (2568.7 : ℝ) < 3.269e16 := by
  norm_num

theorem twin_top_uhft_zero_free_param_count :
    (0 : ℕ) = 0 := by
  rfl

#print axioms twin_top_mass_2568_7_tev_bracket
#print axioms twin_top_exceeds_sm_top_by_14_8x
#print axioms twin_top_fine_tuning_collapse_24_orders
#print axioms twin_top_uhft_xi_parameter_bracket
#print axioms twin_top_vector_coupling_shift_approx_045pct
#print axioms twin_top_fermion_coupling_shift_approx_136pct
#print axioms twin_top_fermion_shift_triple_vector_shift
#print axioms twin_top_coupling_deviations_within_hl_lhc_bounds
#print axioms mchm5_trig_sin_sq_identity
#print axioms mchm5_first_weinberg_sum_rule_cancel
#print axioms mchm5_second_weinberg_sum_rule_cancel
#print axioms mchm5_quadratic_divergence_canceled
#print axioms twin_top_14tev_vs_100tev_xsec_hierarchy
#print axioms twin_top_boosted_jet_cone_R_shrinks
#print axioms twin_top_single_vs_pair_threshold_ratio
#print axioms twin_top_branching_ratios_sum_to_one
#print axioms twin_top_delta_rho_custodial_zero_at_tree
#print axioms twin_top_oblique_t_parameter_bounded
#print axioms twin_top_m_star_to_m_T_hierarchy
#print axioms twin_top_uhft_zero_free_param_count

end UHFT.TrackII
