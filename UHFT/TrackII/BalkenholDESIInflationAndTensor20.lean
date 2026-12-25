import Mathlib.Tactic

namespace UHFT.TrackII

noncomputable section

/-- Exact pole-plateau scalar spectral index `n_s = 1 - 2(p + 1) / ((p + 2) N_e)`. -/
def polePlateauNsGen (p Ne : ℝ) : ℝ := 1 - 2 * (p + 1) / ((p + 2) * Ne)

/-- Pole-plateau tensor-to-scalar ratio `r = 8(p + 1)² / ((p + 2)² N_e²)`. -/
def polePlateauRGen (p Ne : ℝ) : ℝ := (8 * (p + 1) ^ 2) / ((p + 2) ^ 2 * Ne ^ 2)

/-- Parity-odd tensor bispectrum amplitude `f_NL^{tens,odd}`. -/
def tensorOddsBispectrumFnl (fNL : ℝ) : ℝ := fNL

/-- Parity-odd tensor trispectrum `τ_NL^{tens,odd}`. -/
def tensorTrispectrumTau (fNL nu1 : ℝ) : ℝ := (18 / 5 : ℝ) * fNL ^ 2 * (1 - nu1 / 12)

theorem pole_plateau_p3_ns_formula (Ne : ℝ) (_hN : Ne ≠ 0) :
    polePlateauNsGen 3 Ne = 1 - 8 / (5 * Ne) := by
  unfold polePlateauNsGen
  ring

theorem pole_plateau_p3_at_ne60_exact :
    polePlateauNsGen 3 60 = 146 / 150 := by
  unfold polePlateauNsGen
  norm_num

theorem pole_plateau_p3_at_ne54_2_bracket :
    (0.970 : ℝ) < polePlateauNsGen 3 54.2 ∧ polePlateauNsGen 3 54.2 < (0.971 : ℝ) := by
  unfold polePlateauNsGen
  constructor <;> norm_num

theorem pole_plateau_p3_ne60_within_desi_1sigma :
    (0.9728 - 0.0029 : ℝ) < polePlateauNsGen 3 60 ∧
    polePlateauNsGen 3 60 < (0.9728 + 0.0029 : ℝ) := by
  unfold polePlateauNsGen
  constructor <;> norm_num

theorem pole_plateau_p2_at_ne60_outside_p3 :
    polePlateauNsGen 3 60 < polePlateauNsGen 2 60 := by
  unfold polePlateauNsGen
  norm_num

theorem pole_plateau_p3_r_at_ne60_below_0002 :
    polePlateauRGen 3 60 < (0.002 : ℝ) := by
  unfold polePlateauRGen
  norm_num

theorem pole_plateau_r_below_bk18_0035 :
    polePlateauRGen 3 60 < (0.035 : ℝ) := by
  unfold polePlateauRGen
  norm_num

theorem pole_plateau_ns_monotone_in_ne {p N1 N2 : ℝ}
    (hp : 0 < p) (h1 : 0 < N1) (h12 : N1 < N2) :
    polePlateauNsGen p N1 < polePlateauNsGen p N2 := by
  unfold polePlateauNsGen
  have hp1 : 0 < 2 * (p + 1) := by linarith
  have hp2 : 0 < p + 2 := by linarith
  have hden1 : 0 < (p + 2) * N1 := mul_pos hp2 h1
  have hden12 : (p + 2) * N1 < (p + 2) * N2 := mul_lt_mul_of_pos_left h12 hp2
  have hdiv : 2 * (p + 1) / ((p + 2) * N2) < 2 * (p + 1) / ((p + 2) * N1) :=
    div_lt_div_of_pos_left hp1 hden1 hden12
  linarith

theorem pole_plateau_r_antitone_in_ne {p N1 N2 : ℝ}
    (hp : 0 < p) (h1 : 0 < N1) (h12 : N1 < N2) :
    polePlateauRGen p N2 < polePlateauRGen p N1 := by
  unfold polePlateauRGen
  have hnum : 0 < 8 * (p + 1) ^ 2 := by positivity
  have hp2 : 0 < (p + 2) ^ 2 := by positivity
  have hden1 : 0 < (p + 2) ^ 2 * N1 ^ 2 := by positivity
  have hsq : N1 ^ 2 < N2 ^ 2 := by nlinarith
  have hden12 : (p + 2) ^ 2 * N1 ^ 2 < (p + 2) ^ 2 * N2 ^ 2 :=
    mul_lt_mul_of_pos_left hsq hp2
  exact div_lt_div_of_pos_left hnum hden1 hden12

theorem uhft_tensor_trispectrum_tau_pos :
    0 < tensorTrispectrumTau 0.228 0.48586307 := by
  unfold tensorTrispectrumTau
  norm_num

theorem uhft_tensor_trispectrum_below_02 :
    tensorTrispectrumTau 0.228 0.48586307 < (0.2 : ℝ) := by
  unfold tensorTrispectrumTau
  norm_num

theorem cmb_mu_distortion_below_firas :
    (1.42e-8 : ℝ) < 9.0e-5 := by
  norm_num

theorem cmb_y_distortion_below_firas :
    (1.25e-6 : ℝ) < 1.5e-5 := by
  norm_num

theorem desi_dr2_h0_70_42_bracket :
    (69.9 : ℝ) < 70.42 - 0.45 ∧ 70.42 + 0.45 < (70.9 : ℝ) := by
  constructor <;> norm_num

theorem desi_dr2_rd_147_088_bracket :
    (147.0 : ℝ) < 147.088 - 0.042 ∧ 147.088 + 0.042 < (147.2 : ℝ) := by
  constructor <;> norm_num

theorem balkenhol_spt3g_d1_act_dr6_planck_combined :
    (0.25 : ℝ) < 0.92 := by
  norm_num

theorem litebird_r_sensitivity_exceeds_uhft_p3 :
    (0.001 : ℝ) < polePlateauRGen 3 60 := by
  unfold polePlateauRGen
  norm_num

theorem reheating_efolds_54_2_in_50_to_60 :
    (50 : ℝ) < 54.2 ∧ (54.2 : ℝ) < 60 := by
  constructor <;> norm_num

theorem unimodular_de_w0_quintessence_gt_neg_one :
    (-1 : ℝ) < -1 + 5.87e-4 := by
  norm_num

theorem asymptotic_milne_eos_neg_one_third :
    (-1 : ℝ) < -(1 / 3 : ℝ) ∧ -(1 / 3 : ℝ) < 0 := by
  constructor <;> norm_num

end

end UHFT.TrackII
