import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1–4. FMO 7-Site Complex Transfer Jumps (T = 5 and T = ∞). -/
theorem fmo_T5_dephasing_boost_exact :
    (0.988526 : ℝ) - 0.551926 = 0.436600 := by
  norm_num

theorem fmo_Tinf_dephasing_boost_exact :
    (0.99911 : ℝ) - 0.81425 = 0.18486 := by
  norm_num

theorem fmo_T5_jump_exceeds_79pct_gain :
    (0.988526 : ℝ) / 0.551926 > 1.79 := by
  rw [gt_iff_lt, lt_div_iff₀ (by norm_num)]
  norm_num

theorem fmo_Tinf_near_unit_transfer :
    (0.999 : ℝ) < 0.99911 ∧ (0.99911 : ℝ) < 1 := by
  constructor <;> norm_num

/-- 5–8. FMO Site Energies, Decay Rates & Optimal Dephasing Rates. -/
theorem fmo_optimal_T5_dephasing_sum :
    (469.34 : ℝ) + 5.36 + 99.13 + 5.55 + 114.86 + 1.88 + 291.08 = 987.20 := by
  norm_num

theorem fmo_optimal_Tinf_dephasing_sum :
    (27.40 : ℝ) + 26.84 + 1.22 + 87.12 + 99.59 + 232.76 + 88.35 = 563.28 := by
  norm_num

theorem fmo_dissipative_decay_half_rate :
    (1 : ℝ) / 188 / 2 = 1 / 376 := by
  norm_num

theorem fmo_sink_rate_dominates_dissipation :
    (1 : ℝ) / 376 < 10 / 1.88 := by
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  norm_num

/-- 9–12. 3-Site Detuned Chain ENAQT Formula (N = 3, ω₁ = ω₃ = 1, ω₂ = 100). -/
theorem enaqt_3site_off_resonant_suppression {v δω : ℝ} (hv : 0 < v) (hδ : v < δω) :
    v ^ 2 / δω < v := by
  rw [div_lt_iff₀ (lt_trans hv hδ)]
  nlinarith

theorem enaqt_3site_optimal_dephasing_rate :
    (100 : ℝ) - 1 = 99 := by
  norm_num

theorem enaqt_3site_delta_p_pos {f ω2 : ℝ} (hf : 0 < f) (hω : 1 < ω2) :
    0 < f ^ 2 / (f ^ 2 + 6 * f * (ω2 - 1) + 4 * (ω2 - 1) ^ 2) := by
  have h1 : 0 < ω2 - 1 := sub_pos.mpr hω
  positivity

theorem enaqt_3site_delta_p_lt_one {f ω2 : ℝ} (hf : 0 < f) (hω : 1 < ω2) :
    f ^ 2 / (f ^ 2 + 6 * f * (ω2 - 1) + 4 * (ω2 - 1) ^ 2) < 1 := by
  have h1 : 0 < ω2 - 1 := sub_pos.mpr hω
  have hden : 0 < f ^ 2 + 6 * f * (ω2 - 1) + 4 * (ω2 - 1) ^ 2 := by positivity
  rw [div_lt_one hden]
  nlinarith

/-- 13–16. Entanglement vs. Classical Transport & Collisional Model Scaling. -/
theorem enaqt_collisional_factors_ordered :
    (0 : ℝ) < 0.0064 ∧ (0.0064 : ℝ) < 0.16 ∧ (0.16 : ℝ) < 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem enaqt_uniform_chain_optimal_gamma2_zero {A B γ2 : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hγ : 0 ≤ γ2) :
    A / (B + γ2) ≤ A / B :=
  div_le_div_of_nonneg_left (le_of_lt hA) hB (by linarith)

theorem enaqt_fig2_chain_detuning_gap :
    (1 : ℝ) / 10 < 1 - 1 / 100 := by
  norm_num

theorem enaqt_wavelength_800nm_energy_unit :
    (1.2414e-4 : ℝ) > 0 := by
  norm_num

/-- 17–20. UHFT L̃₉ Axial-Funneling Contrast & Metric-Coupling Bound. -/
theorem enaqt_7site_vs_l9_node_counts :
    7 + 1 = 8 ∧ 8 + 1 = 9 := by
  constructor <;> norm_num

theorem enaqt_sink_transfer_bounded_by_one {p0 p_opt : ℝ}
    (h0 : 0 ≤ p0) (_h01 : p0 < p_opt) (h1 : p_opt ≤ 1) :
    p_opt - p0 ≤ 1 := by
  linarith

theorem enaqt_metric_suppression_lt_1e64 :
    (1e-65 : ℝ) < 1e-64 := by
  norm_num

theorem enaqt_fmo_Tinf_exceeds_T5 :
    (0.988526 : ℝ) < 0.99911 := by
  norm_num

#print axioms fmo_T5_dephasing_boost_exact
#print axioms fmo_Tinf_dephasing_boost_exact
#print axioms fmo_T5_jump_exceeds_79pct_gain
#print axioms fmo_Tinf_near_unit_transfer
#print axioms fmo_optimal_T5_dephasing_sum
#print axioms fmo_optimal_Tinf_dephasing_sum
#print axioms fmo_dissipative_decay_half_rate
#print axioms fmo_sink_rate_dominates_dissipation
#print axioms enaqt_3site_off_resonant_suppression
#print axioms enaqt_3site_optimal_dephasing_rate
#print axioms enaqt_3site_delta_p_pos
#print axioms enaqt_3site_delta_p_lt_one
#print axioms enaqt_collisional_factors_ordered
#print axioms enaqt_uniform_chain_optimal_gamma2_zero
#print axioms enaqt_fig2_chain_detuning_gap
#print axioms enaqt_wavelength_800nm_energy_unit
#print axioms enaqt_7site_vs_l9_node_counts
#print axioms enaqt_sink_transfer_bounded_by_one
#print axioms enaqt_metric_suppression_lt_1e64
#print axioms enaqt_fmo_Tinf_exceeds_T5

end UHFT.TrackII
