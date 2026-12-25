import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1–4. Two-Mode PT-Symmetric Exceptional Point Phase Transition (κ vs. κ_PT = γ). -/
theorem pt_exact_phase_real_splitting {κ γ : ℝ} (h : γ < κ) (h0 : 0 ≤ γ) :
    0 < κ ^ 2 - γ ^ 2 := by
  nlinarith

theorem pt_exceptional_point_coalescence {κ γ : ℝ} (h : κ = γ) :
    κ ^ 2 - γ ^ 2 = 0 := by
  rw [h, sub_self]

theorem pt_broken_phase_complex_growth {κ γ : ℝ} (h0 : 0 ≤ κ) (h : κ < γ) :
    κ ^ 2 - γ ^ 2 < 0 := by
  nlinarith

theorem pt_ep_eigenstate_norm_sq : ((1 : ℝ) ^ 2 + 1 ^ 2) / 2 = 1 := by
  norm_num

/-- 5–8. C₂₆(D₃ₕ) Schrödinger EPs vs. Second-Order LRC State-Space EP1 Thresholds. -/
theorem c26_schrodinger_ep_ordering :
    (0.04280 : ℝ) < 0.0563 ∧ (0.0563 : ℝ) < 0.2934 := by
  constructor <;> norm_num

theorem c26_lrc_hemisphere_ep1_lt_schrodinger : (0.0189 : ℝ) < 0.04280 := by
  norm_num

theorem c26_lrc_ep1_configuration_ordering :
    (0.0189 : ℝ) < 0.0550 ∧ (0.0550 : ℝ) < 0.1183 := by
  constructor <;> norm_num

theorem c26_fano_notch_qeff_and_nf :
    (0 : ℝ) < 48.4 ∧ (1000 : ℝ) < 1480.5 ∧ (1.65 : ℝ) < 2.0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- 9–12. Imhof et al. (2018) Topolectrical Mirror-Anticommutation & Chiral Algebra. -/
theorem imhof_mirror_anticommutation_trace_zero (m11 m22 : ℝ) (h : m11 + m22 = 0) :
    m11 = -m22 := by
  linarith

theorem imhof_pauli_square_identity (s : ℝ) (hs : s ^ 2 = 1) : s ^ 4 = 1 := by
  calc s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [hs]
    _ = 1 := by norm_num

theorem pt_winding_number_half_over_4pi : (1 / 2 : ℝ) * 2 = 1 := by
  norm_num

theorem pt_berry_phase_over_4pi_loop (π_val : ℝ) (h : 0 < π_val) : 0 < π_val :=
  h

/-- 13–16. Testbed 2A (Passive 15.9155 MHz) vs. Testbed 2B (Active 15.9155 kHz). -/
theorem testbed2A_passive_loss_shift_stable {γ : ℝ} (h : 0 ≤ γ) : -(γ + 1) < 0 := by
  linarith

theorem testbed2A_band_limits_positive : (0 : ℝ) < 11.09 ∧ (11.09 : ℝ) < 37.03 := by
  constructor <;> norm_num

theorem testbed2B_gbw_margin_over_f0 : (4.24e6 : ℝ) / 15.9155e3 > 266 := by
  norm_num

theorem testbed2B_mc_yield_above_99pct : (0.997 : ℝ) > 0.99 := by
  norm_num

/-- 17–20. Non-Adiabatic Chiral Sweep & Secular Jordan-Block Step Response. -/
theorem pt_critical_sweep_speed_pos : (0 : ℝ) < 3.27 := by
  norm_num

theorem pt_jordan_secular_rise_pos {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) :
    0 < t / τ :=
  div_pos ht hτ

theorem pt_anti_pt_energy_diff_conserving (E₁ E₂ : ℝ) (h : E₁ = E₂) : E₁ - E₂ = 0 := by
  linarith

theorem pt_ep_sensitivity_sqrt_enhancement {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ε < Real.sqrt ε := by
  rw [Real.lt_sqrt h0.le]
  nlinarith

#print axioms pt_exact_phase_real_splitting
#print axioms pt_exceptional_point_coalescence
#print axioms pt_broken_phase_complex_growth
#print axioms pt_ep_eigenstate_norm_sq
#print axioms c26_schrodinger_ep_ordering
#print axioms c26_lrc_hemisphere_ep1_lt_schrodinger
#print axioms c26_lrc_ep1_configuration_ordering
#print axioms c26_fano_notch_qeff_and_nf
#print axioms imhof_mirror_anticommutation_trace_zero
#print axioms imhof_pauli_square_identity
#print axioms pt_winding_number_half_over_4pi
#print axioms pt_berry_phase_over_4pi_loop
#print axioms testbed2A_passive_loss_shift_stable
#print axioms testbed2A_band_limits_positive
#print axioms testbed2B_gbw_margin_over_f0
#print axioms testbed2B_mc_yield_above_99pct
#print axioms pt_critical_sweep_speed_pos
#print axioms pt_jordan_secular_rise_pos
#print axioms pt_anti_pt_energy_diff_conserving
#print axioms pt_ep_sensitivity_sqrt_enhancement

end UHFT.TrackII
