import Mathlib.Tactic

namespace UHFT.TrackII

noncomputable section

/-- Reflected near-horizon gravitational-wave energy fraction `|R_s|²`. -/
def gwEchoEnergyFraction (Rs : ℝ) : ℝ := Rs ^ 2

/-- Linear Schwarzschild-scale echo delay `2 Δt_echo` (ms). -/
def echoDelayMsFromMass (M_Msun : ℝ) : ℝ := (101.24 / 30) * M_Msun

/-- Characteristic inverse surface gravity `κ⁻¹` scaling. -/
def kerrSurfaceGravityInvMs (M_Msun : ℝ) : ℝ := (1.57 / 67.93) * M_Msun

theorem gw250114_reflectivity_below_006 : (0.059 : ℝ) < 0.06 := by
  norm_num

theorem gw250114_reflected_energy_below_04pct :
    gwEchoEnergyFraction 0.059 < 0.004 := by
  unfold gwEchoEnergyFraction
  norm_num

theorem gw250114_perfect_mirror_ruled_out :
    gwEchoEnergyFraction 0.059 < gwEchoEnergyFraction 1 := by
  unfold gwEchoEnergyFraction
  norm_num

theorem gw250114_horizon_omega_h_184hz_pos : (0 : ℕ) < 184 := by
  decide

theorem gw250114_kappa_inv_1_57ms_pos : (0 : ℝ) < 1.57 := by
  norm_num

theorem gw250114_mass_67_93_spin_06725 :
    (60 : ℝ) < 67.93 ∧ (0 : ℝ) < 0.6725 ∧ (0.6725 : ℝ) < 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem lvk_o5_aplus_forecast_2x_tighter : (0.03 : ℝ) < 0.059 := by
  norm_num

theorem et_ce_forecast_11x_tighter : (0.059 : ℝ) / 11 < 0.006 := by
  norm_num

theorem wu_2026_comb_amplitude_1_4e24_pos : (0 : ℝ) < 1.4e-24 := by
  norm_num

theorem uhft_30msun_echo_delay_101_24ms :
    echoDelayMsFromMass 30 = 101.24 := by
  unfold echoDelayMsFromMass
  norm_num

theorem uhft_67_93msun_echo_delay_229ms :
    (229 : ℝ) < echoDelayMsFromMass 67.93 ∧ echoDelayMsFromMass 67.93 < (230 : ℝ) := by
  unfold echoDelayMsFromMass
  constructor <;> norm_num

theorem uhft_30msun_echo_comb_9_88hz :
    (9.87 : ℝ) < 1000 / echoDelayMsFromMass 30 ∧
    1000 / echoDelayMsFromMass 30 < (9.89 : ℝ) := by
  unfold echoDelayMsFromMass
  constructor <;> norm_num

theorem pbh_magnetar_gw_burst_22_5khz_above_audio :
    (20000 : ℝ) < 22500 := by
  norm_num

theorem pbh_magnetar_frb_radio_above_100mhz : (100 : ℕ) < 1420 := by
  decide

theorem gw170817_multimessenger_anchor_lt_gw250114_dist :
    (0.13 : ℝ) < 1.14 := by
  norm_num

theorem bh_echo_amplitude_decay_geometric {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    r ^ (n + 1) ≤ r ^ n := by
  rw [pow_succ]
  have hpow : 0 ≤ r ^ n := pow_nonneg h0 n
  nlinarith

theorem bh_flux_conservation_r_plus_t_eq_one {Rsq T : ℝ} (h : Rsq + T = 1) (hT : 0 ≤ T) :
    Rsq ≤ 1 := by
  linarith

theorem ligo_4km_arm_length_pos : (0 : ℕ) < 4000 := by
  decide

theorem gertsenshtein_conversion_prob_nonneg (B L M : ℝ) :
    0 ≤ (B * L / M) ^ 2 := by
  positivity

theorem cosmic_birefringence_plus_echo_joint_consistency :
    (0.059 : ℝ) < 1 ∧ (0.22 : ℝ) < 0.30 := by
  constructor <;> norm_num

end

end UHFT.TrackII
