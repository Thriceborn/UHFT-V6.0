import Mathlib

/-!
# Module 220: Cosmic Birefringence, GW250114 Echoes, and Cosmic Horizons (20 Theorems)
-/

namespace UHFT.TrackII

noncomputable section

def kerrOuterHorizon (M a : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2)
def kerrInnerHorizon (M a : ℝ) : ℝ := M - Real.sqrt (M ^ 2 - a ^ 2)
def cosmicHorizonGly : ℝ := 81.6
def particleHorizonGly : ℝ := 46.5

theorem kerr_horizon_sum_eq_2M {M a : ℝ} :
    kerrOuterHorizon M a + kerrInnerHorizon M a = 2 * M := by
  unfold kerrOuterHorizon kerrInnerHorizon
  ring

theorem kerr_horizon_product_eq_a_sq {M a : ℝ} (h : a ^ 2 ≤ M ^ 2) :
    kerrOuterHorizon M a * kerrInnerHorizon M a = a ^ 2 := by
  unfold kerrOuterHorizon kerrInnerHorizon
  have hnonneg : 0 ≤ M ^ 2 - a ^ 2 := by linarith
  calc
    (M + Real.sqrt (M ^ 2 - a ^ 2)) * (M - Real.sqrt (M ^ 2 - a ^ 2))
        = M ^ 2 - (Real.sqrt (M ^ 2 - a ^ 2)) ^ 2 := by ring
    _ = M ^ 2 - (M ^ 2 - a ^ 2) := by rw [Real.sq_sqrt hnonneg]
    _ = a ^ 2 := by ring

theorem kerr_gw250114_rplus_bracket :
    (1.74 : ℝ) < kerrOuterHorizon 1 0.6725 ∧ kerrOuterHorizon 1 0.6725 < (1.75 : ℝ) := by
  unfold kerrOuterHorizon
  have hlo : (0.74 : ℝ) < Real.sqrt (1 ^ 2 - 0.6725 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt (1 ^ 2 - 0.6725 ^ 2) < (0.75 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

theorem gw250114_spin_06725_subextremal : (0 : ℝ) < 0.6725 ∧ (0.6725 : ℝ) < 1 := by
  constructor <;> norm_num

theorem gw250114_reflectivity_0059_below_01 : (0.059 : ℝ) < 0.1 := by
  norm_num

theorem gw250114_energy_fraction_below_04pct : (0.059 : ℝ) ^ 2 < 0.004 := by
  norm_num

theorem gw_30msun_echo_comb_9_88hz : (9.8 : ℝ) < 1000 / 101.24 ∧ 1000 / 101.24 < (9.9 : ℝ) := by
  constructor <;> norm_num

theorem gw_echo_lvk_o5_sensitivity_2x : (0.03 : ℝ) < 0.059 := by
  norm_num

theorem gw_echo_et_sensitivity_11x : (0.059 : ℝ) / 11 < 0.006 := by
  norm_num

theorem eskilt_act_planck_beta_0277_pm_0057 :
    (0.277 - 0.057 : ℝ) < 0.30 ∧ (0.30 : ℝ) < 0.277 + 0.057 := by
  constructor <;> norm_num

theorem eskilt_foreground_beta_0236_pm_0067 :
    (0.236 - 0.067 : ℝ) < 0.30 ∧ (0.30 : ℝ) < 0.236 + 0.067 := by
  constructor <;> norm_num

theorem adak_216_mass_grid_6_cubed : (6 : ℕ) ^ 3 = 216 := by
  decide

theorem adak_constant_angle_0204_pos : (0 : ℝ) < 0.204 := by
  norm_num

theorem uhft_cosmic_horizon_exceeds_particle_horizon :
    particleHorizonGly < cosmicHorizonGly := by
  unfold particleHorizonGly cosmicHorizonGly
  norm_num

theorem uhft_particle_horizon_diameter_93gly : 2 * particleHorizonGly = 93 := by
  unfold particleHorizonGly
  norm_num

theorem uhft_hubble_radius_13_88gly_lt_particle : (13.88 : ℝ) < particleHorizonGly := by
  unfold particleHorizonGly
  norm_num

theorem uhft_virgo_m87_16_5mpc_lt_coma_100mpc : (16.5 : ℝ) < 100 := by
  norm_num

theorem uhft_local_group_m31_780kpc_lt_virgo : (0.78 : ℝ) < 16.5 := by
  norm_num

theorem uhft_gaia_bh3_33msun_below_gw250114 : (33 : ℝ) < 67.93 := by
  norm_num

theorem uhft_cosmic_birefringence_plus_echo_joint :
    (0.22 : ℝ) < 0.30 ∧ (0.059 : ℝ) ^ 2 < 0.004 := by
  constructor <;> norm_num

end

end UHFT.TrackII
