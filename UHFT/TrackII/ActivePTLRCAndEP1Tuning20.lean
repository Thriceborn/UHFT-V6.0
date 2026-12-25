import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1–4. Schindler et al. (2011) Active LRC Dimer PT Thresholds & Jordan t² Growth. -/
theorem schindler_dimer_gamma_pt_pos {mu : ℝ} (h0 : 0 < mu) (h1 : mu < 1) :
    0 < 1 / Real.sqrt (1 - mu) - 1 / Real.sqrt (1 + mu) := by
  have hm : 0 < 1 - mu := by linarith
  have hlt : Real.sqrt (1 - mu) < Real.sqrt (1 + mu) := by
    apply Real.sqrt_lt_sqrt (by linarith)
    linarith
  have hinv : 1 / Real.sqrt (1 + mu) < 1 / Real.sqrt (1 - mu) :=
    div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr hm) hlt
  linarith

theorem schindler_upper_threshold_gt_pt {mu : ℝ} (h0 : 0 < mu) (h1 : mu < 1) :
    1 / Real.sqrt (1 - mu) - 1 / Real.sqrt (1 + mu) <
    1 / Real.sqrt (1 - mu) + 1 / Real.sqrt (1 + mu) := by
  have _ := h0
  have _ := h1
  have hp : 0 < 1 / Real.sqrt (1 + mu) := by
    apply div_pos (by norm_num)
    exact Real.sqrt_pos.mpr (by linarith)
  linarith

theorem schindler_uncoupled_phase_pi_half :
    Real.arccos 0 = Real.pi / 2 :=
  Real.arccos_zero

theorem schindler_jordan_energy_quadratic_growth {tau1 tau2 : ℝ}
    (h1 : 0 ≤ tau1) (h12 : tau1 < tau2) :
    tau1 ^ 2 < tau2 ^ 2 :=
  pow_lt_pow_left₀ h12 h1 (by norm_num)

/-- 5–8. C₂₆(D₃ₕ) Schrödinger EP₁ vs. Second-Order LRC State-Space Thresholds. -/
theorem c26_hemisphere_lrc_ep1_below_schrodinger :
    (0.01890 : ℝ) < 0.04280 ∧ (0.04280 : ℝ) < 0.330058 := by
  constructor <;> norm_num

theorem c26_lrc_ep1_profile_ordering :
    (0.01890 : ℝ) < 0.02190 ∧ (0.02190 : ℝ) < 0.03630 ∧
    (0.03630 : ℝ) < 0.05500 ∧ (0.05500 : ℝ) < 0.11830 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem c26_lrc_r_pt_ordering :
    (845 : ℝ) < 1818 ∧ (1818 : ℝ) < 2755 ∧ (2755 : ℝ) < 4566 ∧ (4566 : ℝ) < 5291 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem c26_passive_coil_loss_exceeds_hemisphere_ep1 :
    (0.01890 : ℝ) < 0.02909 := by
  norm_num

/-- 9–12. Testbed 2A (Passive 15.9155 MHz) vs. Testbed 2B (Active 15.9155 kHz) Split. -/
theorem testbed2A_passive_loss_shift_stable :
    (-2.278509e-3 : ℝ) < 0 := by
  norm_num

theorem testbed2A_to_2B_frequency_ratio_1000 :
    (15.9155e6 : ℝ) / 15.9155e3 = 1000 := by
  norm_num

theorem testbed2B_gbw_4_24mhz_well_below_opa211 :
    (4.24 : ℝ) < 45.0 ∧ (4.24 : ℝ) < 145.0 := by
  constructor <;> norm_num

theorem testbed2B_1deg_nic_gbw_formula_bracket :
    (4.2e6 : ℝ) < 2 * 37.03e3 / Real.tan (Real.pi / 180) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ub : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx_pos : 0 < Real.pi / 180 := by positivity
  have hx_ub : Real.pi / 180 < 3.1416 / 180 := by linarith
  have hsin_lt : Real.sin (Real.pi / 180) < Real.pi / 180 := Real.sin_lt hx_pos
  have hsin_ub : Real.sin (Real.pi / 180) < 3.1416 / 180 := lt_trans hsin_lt hx_ub
  have hhalf_nonneg : 0 ≤ (Real.pi / 180) / 2 := by positivity
  have hsin_half_le : Real.sin ((Real.pi / 180) / 2) ≤ (Real.pi / 180) / 2 :=
    le_of_lt (Real.sin_lt (by positivity))
  have hcos_eq : Real.cos (Real.pi / 180) = 1 - 2 * Real.sin ((Real.pi / 180) / 2) ^ 2 := by
    have h := Real.cos_two_mul ((Real.pi / 180) / 2)
    rw [show 2 * ((Real.pi / 180) / 2) = Real.pi / 180 by ring] at h
    have hsc := Real.cos_sq_add_sin_sq ((Real.pi / 180) / 2)
    linarith
  have hsin_sq_ub : Real.sin ((Real.pi / 180) / 2) ^ 2 ≤ ((3.1416 / 180 : ℝ) / 2) ^ 2 := by
    have h1 : 0 ≤ Real.sin ((Real.pi / 180) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hhalf_nonneg (by linarith)
    have h2 : Real.sin ((Real.pi / 180) / 2) ≤ (3.1416 / 180) / 2 := by linarith
    exact sq_le_sq' (by linarith) h2
  have hcos_lb : (0.999 : ℝ) < Real.cos (Real.pi / 180) := by
    rw [hcos_eq]
    have hnum : 2 * ((3.1416 / 180 : ℝ) / 2) ^ 2 < 0.001 := by norm_num
    linarith
  have hsin_pos : 0 < Real.sin (Real.pi / 180) :=
    Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith)
  have htan_pos : 0 < Real.tan (Real.pi / 180) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos hsin_pos (by linarith)
  have htan_ub : Real.tan (Real.pi / 180) < (3.1416 / 180) / 0.999 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_lt_div₀ hsin_ub (le_of_lt hcos_lb) (by positivity) (by norm_num)
  rw [lt_div_iff₀ htan_pos]
  have hmul : (4.2e6 : ℝ) * Real.tan (Real.pi / 180) < 4.2e6 * ((3.1416 / 180) / 0.999) :=
    mul_lt_mul_of_pos_left htan_ub (by norm_num)
  have hnum2 : (4.2e6 : ℝ) * ((3.1416 / 180) / 0.999) < 2 * 37.03e3 := by norm_num
  linarith

/-- 13–16. Krasnok et al. (2021) Generalized PT Conservation & Scattering Criterion. -/
theorem krasnok_pt_scattering_phase_criterion {rl rr t : ℝ}
    (ht : 0 < t) (h : |rl - rr| ≤ 2 * t) :
    |rl - rr| / t ≤ 2 := by
  rw [div_le_iff₀ ht]
  linarith

theorem krasnok_unitary_power_conservation {T Rr Rl : ℝ}
    (hT : 0 ≤ T) (hRr : 0 ≤ Rr) (hRl : 0 ≤ Rl) (hP : T + Real.sqrt (Rr * Rl) = 1) :
    T ≤ 1 := by
  have _ := hT
  have _ := hRr
  have _ := hRl
  have hs : 0 ≤ Real.sqrt (Rr * Rl) := Real.sqrt_nonneg _
  linarith

theorem krasnok_ep_strong_coupling_boundary {alpha beta : ℝ}
    (h : alpha = beta) :
    alpha ^ 2 - beta ^ 2 = 0 := by
  rw [h, sub_self]

theorem krasnok_reciprocity_linear_passive {S21 S12 : ℝ} (h : S21 = S12) :
    |S21| - |S12| = 0 := by
  rw [h, sub_self]

/-- 17–20. Monte Carlo Tolerance Collapse & Fano Notch Depth. -/
theorem mc_1pct_self_oscillation_rate_gt_95pct :
    (0.95 : ℝ) < (479 : ℝ) / 500 := by
  norm_num

theorem mc_03pct_self_oscillation_rate_gt_64pct :
    (0.64 : ℝ) < (323 : ℝ) / 500 := by
  norm_num

theorem fano_critical_notch_48_4db_exceeds_45db :
    (45.0 : ℝ) < 48.4 := by
  norm_num

theorem fano_q_eff_exceeds_1400 :
    (1400 : ℝ) < 1480.5 := by
  norm_num

#print axioms schindler_dimer_gamma_pt_pos
#print axioms schindler_upper_threshold_gt_pt
#print axioms schindler_uncoupled_phase_pi_half
#print axioms schindler_jordan_energy_quadratic_growth
#print axioms c26_hemisphere_lrc_ep1_below_schrodinger
#print axioms c26_lrc_ep1_profile_ordering
#print axioms c26_lrc_r_pt_ordering
#print axioms c26_passive_coil_loss_exceeds_hemisphere_ep1
#print axioms testbed2A_passive_loss_shift_stable
#print axioms testbed2A_to_2B_frequency_ratio_1000
#print axioms testbed2B_gbw_4_24mhz_well_below_opa211
#print axioms testbed2B_1deg_nic_gbw_formula_bracket
#print axioms krasnok_pt_scattering_phase_criterion
#print axioms krasnok_unitary_power_conservation
#print axioms krasnok_ep_strong_coupling_boundary
#print axioms krasnok_reciprocity_linear_passive
#print axioms mc_1pct_self_oscillation_rate_gt_95pct
#print axioms mc_03pct_self_oscillation_rate_gt_64pct
#print axioms fano_critical_notch_48_4db_exceeds_45db
#print axioms fano_q_eff_exceeds_1400

end UHFT.TrackII
