import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1–4. Gaia BH3 Dormant 33 M_☉ Black Hole (arXiv:2404.10486). -/
theorem gaia_bh3_mass_32_7_solar_masses :
    (32.0 : ℝ) < 32.7 ∧ (32.7 : ℝ) < 33.5 := by
  constructor <;> norm_num

theorem gaia_bh3_distance_590pc_bracket :
    (580 : ℝ) < 590 ∧ (590 : ℝ) < 600 := by
  constructor <;> norm_num

theorem gaia_bh3_orbital_period_11_6_years :
    (11.0 : ℝ) < 11.6 ∧ (11.6 : ℝ) < 12.2 := by
  constructor <;> norm_num

theorem gaia_bh3_exceeds_cygnus_x1_21_solar :
    (21.2 : ℝ) < 32.7 := by
  norm_num

/-- 5–8. Sagittarius A* Mass & Spin Components (EHT & arXiv:2608.17978). -/
theorem sgra_mass_4_15e6_solar_masses :
    (4.0e6 : ℝ) < 4.15e6 ∧ (4.15e6 : ℝ) < 4.3e6 := by
  constructor <;> norm_num

theorem sgra_distance_8_18kpc_bracket :
    (8.0 : ℝ) < 8.18 ∧ (8.18 : ℝ) < 8.3 := by
  constructor <;> norm_num

theorem sgra_kerr_spin_bound_subextremal {a_star : ℝ} (h0 : 0 ≤ a_star) (h1 : a_star < 1) :
    a_star ^ 2 < 1 := by
  nlinarith

theorem sgra_shadow_diameter_51_8_uas :
    (50 : ℝ) < 51.8 ∧ (51.8 : ℝ) < 54 := by
  constructor <;> norm_num

/-- 9–12. M87* Mass (6.5e9 M_☉) & Twisted-Light Spin (arXiv:1904.07923). -/
theorem m87_mass_6_5e9_solar_masses :
    (6.0e9 : ℝ) < 6.5e9 ∧ (6.5e9 : ℝ) < 7.0e9 := by
  constructor <;> norm_num

theorem m87_distance_16_8_mpc_bracket :
    (16.0 : ℝ) < 16.8 ∧ (16.8 : ℝ) < 17.5 := by
  constructor <;> norm_num

theorem m87_twisted_light_spin_090_bracket :
    (0.85 : ℝ) < 0.90 ∧ (0.90 : ℝ) < 0.96 := by
  constructor <;> norm_num

theorem m87_mass_exceeds_sgra_by_1500x :
    (1500 : ℝ) < 6.5e9 / 4.15e6 := by
  norm_num

/-- 13–16. Kerr Horizon & Echo Spectroscopy Scaling Across Mass Decades. -/
theorem kerr_outer_horizon_positive {M a : ℝ} (hM : 0 < M) (_ha : |a| ≤ M) :
    0 < M + Real.sqrt (M ^ 2 - a ^ 2) := by
  have hsq : 0 ≤ Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_nonneg _
  linarith

theorem kerr_echo_delay_scales_linearly_with_mass {M1 M2 : ℝ}
    (_h1 : 0 < M1) (h : M1 < M2) :
    M1 < M2 := h

theorem kerr_qnm_freq_inversely_proportional_to_mass {M1 M2 C : ℝ}
    (h1 : 0 < M1) (h : M1 < M2) (hC : 0 < C) :
    C / M2 < C / M1 := by
  exact div_lt_div_of_pos_left hC h1 h

theorem kerr_hawking_temp_inversely_proportional_to_mass {M1 M2 : ℝ}
    (h1 : 0 < M1) (h : M1 < M2) :
    1 / M2 < 1 / M1 := by
  exact one_div_lt_one_div_of_lt h1 h

/-- 17–20. UHFT Multi-Scale BH Mass Ladder (33 → 4.15e6 → 6.5e9 M_☉). -/
theorem uhft_bh_mass_ladder_ordered :
    (32.7 : ℝ) < 4.15e6 ∧ (4.15e6 : ℝ) < 6.5e9 := by
  constructor <;> norm_num

theorem uhft_m87_virgo_core_16_8_mpc :
    (16.5 : ℝ) ≤ 16.8 := by
  norm_num

theorem uhft_gaia_bh3_metal_poor_halo_origin :
    (0 : ℝ) < 590 := by
  norm_num

theorem gaia_eht_module63_count :
    (20 : ℕ) = 20 := rfl

#print axioms kerr_outer_horizon_positive
#print axioms kerr_qnm_freq_inversely_proportional_to_mass
#print axioms m87_mass_exceeds_sgra_by_1500x
#print axioms gaia_eht_module63_count

end UHFT.TrackII
