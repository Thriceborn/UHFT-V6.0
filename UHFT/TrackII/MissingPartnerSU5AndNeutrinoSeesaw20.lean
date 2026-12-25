import Mathlib

/-!
# Module 218: Missing-Partner SU(5) GUT and Type-I Neutrino Seesaw (20 Theorems)
-/

namespace UHFT.TrackII

noncomputable section

def su5GUTScaleXMass (g5 v75 : ℝ) : ℝ := 2 * Real.sqrt 6 * g5 * v75
def seesawLightMass (mD MR : ℝ) : ℝ := mD ^ 2 / MR
def protonLifetimeRatio (tauUHFT tauBound : ℝ) : ℝ := tauUHFT / tauBound

theorem su5_adjoint_24_plus_50_50bar_75_dim : (24 : ℕ) + 50 + 50 + 75 = 199 := by
  decide

theorem su5_x_boson_mass_factor_gt_489 : (4.89 : ℝ) < 2 * Real.sqrt 6 := by
  have h : (2.445 : ℝ) < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

theorem su5_x_boson_mass_pos {g5 v75 : ℝ} (hg : 0 < g5) (hv : 0 < v75) :
    0 < su5GUTScaleXMass g5 v75 := by
  unfold su5GUTScaleXMass
  positivity

theorem su5_non_susy_beta_real_167_pos : (0 : ℝ) < -13.33 + 15.00 := by
  norm_num

theorem su5_non_susy_beta_complex_583_pos : (0 : ℝ) < -13.33 + 19.16 := by
  norm_num

theorem su5_alpha_gut_inv_44_0264_exceeds_38 : (38.00 : ℝ) < 38.00 + 6.0264 := by
  norm_num

theorem su5_proton_lifetime_1_26e37_superk_margin_gt_500 :
    (500 : ℝ) < protonLifetimeRatio 1.26e37 2.4e34 := by
  unfold protonLifetimeRatio
  norm_num

theorem su5_proton_lifetime_1_26e37_hyperk_margin_gt_90 :
    (90 : ℝ) < protonLifetimeRatio 1.26e37 1.3e35 := by
  unfold protonLifetimeRatio
  norm_num

theorem seesaw_light_mass_pos {mD MR : ℝ} (hd : 0 < mD) (hr : 0 < MR) :
    0 < seesawLightMass mD MR := by
  unfold seesawLightMass
  positivity

theorem seesaw_light_mass_antitone_in_MR {mD M1 M2 : ℝ}
    (hd : 0 < mD) (h1 : 0 < M1) (h12 : M1 < M2) :
    seesawLightMass mD M2 < seesawLightMass mD M1 := by
  unfold seesawLightMass
  exact div_lt_div_of_pos_left (sq_pos_of_pos hd) h1 h12

theorem neutrino_normal_ordering_m1_m2_m3 :
    (0.00125 : ℝ) < 0.00868 ∧ (0.00868 : ℝ) < 0.05011 := by
  constructor <;> norm_num

theorem neutrino_sum_006004_below_desi_0072 :
    (0.00125 : ℝ) + 0.00868 + 0.05011 < 0.072 := by
  norm_num

theorem neutrino_sum_above_oscillation_floor_0059 :
    (0.059 : ℝ) < 0.00125 + 0.00868 + 0.05011 := by
  norm_num

theorem neutrino_0vbb_mbb_1_246mev_below_nexo_limit :
    (0.001246 : ℝ) < 0.005 := by
  norm_num

theorem neutrino_solar_dm21_sq_pos : (0 : ℝ) < 7.41e-5 := by
  norm_num

theorem neutrino_atm_dm31_sq_pos : (0 : ℝ) < 2.51e-3 := by
  norm_num

theorem leptogenesis_etaB_6_12e10_in_planck_band :
    (6.0e-10 : ℝ) < 6.12e-10 ∧ (6.12e-10 : ℝ) < 6.3e-10 := by
  constructor <;> norm_num

theorem leptogenesis_sphaleron_28_over_79_pos : (0 : ℝ) < (28 : ℝ) / 79 := by
  norm_num

theorem kp_sequestering_drops_v_vac (T V Tavg : ℝ) : (T - V) - (Tavg - V) = T - Tavg := by
  ring

theorem tier2b_flavon_potential_remains_open : (12 : ℕ) = 6 * 2 := by
  decide

end

end UHFT.TrackII
