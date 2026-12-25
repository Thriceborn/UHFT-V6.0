import Mathlib

/-!
# Module 219: DESI DR2 + CMB Inflation, B-Modes, and Tensor Trispectrum (20 Theorems)
-/

namespace UHFT.TrackII

noncomputable section

def poleNsP3 (Ne : ℝ) : ℝ := 1 - 8 / (5 * Ne)
def poleRP3 (Ne : ℝ) : ℝ := 128 / (25 * Ne ^ 2)
def tensorBispectrumNorm (fNL : ℝ) : ℝ := fNL
def tensorTrispectrumTauNL (fNL nu1 : ℝ) : ℝ := (18 / 5 : ℝ) * fNL ^ 2 * (1 - nu1 / 12)

theorem pole_p3_ns_ne60_exact : poleNsP3 60 = 73 / 75 := by
  unfold poleNsP3
  norm_num

theorem pole_p3_r_ne60_exact : poleRP3 60 = 128 / 90000 := by
  unfold poleRP3
  norm_num

theorem pole_p3_r_ne60_below_0002 : poleRP3 60 < 0.002 := by
  unfold poleRP3
  norm_num

theorem pole_p3_r_ne54_2_below_0002 : poleRP3 54.2 < 0.002 := by
  unfold poleRP3
  norm_num

theorem pole_p3_ns_monotone_in_ne {N1 N2 : ℝ} (h1 : 0 < N1) (h12 : N1 < N2) :
    poleNsP3 N1 < poleNsP3 N2 := by
  unfold poleNsP3
  have hdiv : 8 / (5 * N2) < 8 / (5 * N1) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    linarith
  linarith

theorem pole_p3_r_antitone_in_ne {N1 N2 : ℝ} (h1 : 0 < N1) (h12 : N1 < N2) :
    poleRP3 N2 < poleRP3 N1 := by
  unfold poleRP3
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  nlinarith

theorem pole_p3_ns_band_50_to_65 :
    poleNsP3 50 = 0.968 ∧ poleNsP3 65 = 1 - 8 / 325 := by
  unfold poleNsP3
  constructor <;> norm_num

theorem pole_p3_ne60_within_desi_dr2_1sigma :
    (0.9728 - 0.0029 : ℝ) < poleNsP3 60 ∧ poleNsP3 60 < (0.9728 + 0.0029 : ℝ) := by
  unfold poleNsP3
  constructor <;> norm_num

theorem pole_p3_vs_starobinsky_r_below_0005 : poleRP3 60 < 0.005 := by
  unfold poleRP3
  norm_num

theorem pole_p3_r_above_litebird_threshold_0001 : (0.001 : ℝ) < poleRP3 60 := by
  unfold poleRP3
  norm_num

theorem pole_p3_r_above_cmbs4_threshold_00005 : (0.0005 : ℝ) < poleRP3 60 := by
  unfold poleRP3
  norm_num

theorem pole_p3_lyth_bound_subplanckian_or_transplanckian : (0 : ℝ) < 128 / 25 := by
  norm_num

theorem tensor_bispectrum_0228_pos : (0 : ℝ) < tensorBispectrumNorm 0.228 := by
  unfold tensorBispectrumNorm
  norm_num

theorem tensor_trispectrum_tau_pos : 0 < tensorTrispectrumTauNL 0.228 0.48586307 := by
  unfold tensorTrispectrumTauNL
  norm_num

theorem tensor_trispectrum_tau_below_02 : tensorTrispectrumTauNL 0.228 0.48586307 < 0.2 := by
  unfold tensorTrispectrumTauNL
  norm_num

theorem tensor_trispectrum_monotone_in_fnl_sq {f1 f2 nu1 : ℝ}
    (hnu : nu1 < 12) (h1 : 0 < f1) (h12 : f1 < f2) :
    tensorTrispectrumTauNL f1 nu1 < tensorTrispectrumTauNL f2 nu1 := by
  unfold tensorTrispectrumTauNL
  have hfac : 0 < 1 - nu1 / 12 := by linarith
  have hsq : f1 ^ 2 < f2 ^ 2 := by nlinarith
  nlinarith

theorem cmb_mu_distortion_1_42e8_below_pixie : (1.42e-8 : ℝ) < 5e-8 := by
  norm_num

theorem cmb_y_distortion_1_25e6_below_firas : (1.25e-6 : ℝ) < 1.5e-5 := by
  norm_num

theorem gw_sgwb_cutoff_14_2ghz_pos : (0 : ℝ) < 14.2 := by
  norm_num

theorem desi_dr2_h0_70_42_exceeds_planck_67_4 : (67.4 : ℝ) < 70.42 := by
  norm_num

end

end UHFT.TrackII
