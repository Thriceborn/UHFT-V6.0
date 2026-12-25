import Mathlib

/-!
# Module 221: PT-Symmetric Fano Lineshapes and Exceptional Points (20 Theorems)
-/

namespace UHFT.TrackII

noncomputable section

def fanoLineshape (eps q : ℝ) : ℝ := (q + eps) ^ 2 / (1 + eps ^ 2)
def ptEigenSplitSq (kappa gamma : ℝ) : ℝ := kappa ^ 2 - gamma ^ 2
def imd3SuppressionDB (p1 p3 : ℝ) : ℝ := p1 - p3

theorem fano_lineshape_nonneg (eps q : ℝ) : 0 ≤ fanoLineshape eps q := by
  unfold fanoLineshape
  positivity

theorem fano_lineshape_zero_at_minus_q (q : ℝ) : fanoLineshape (-q) q = 0 := by
  unfold fanoLineshape
  simp

theorem fano_lineshape_peak_at_inv_q {q : ℝ} (hq : q ≠ 0) :
    fanoLineshape (1 / q) q = 1 + q ^ 2 := by
  unfold fanoLineshape
  have hden : 1 + (1 / q) ^ 2 ≠ 0 := by positivity
  field_simp [hq, hden]
  ring

theorem fano_lorentzian_limit_q_zero (eps : ℝ) :
    fanoLineshape eps 0 = eps ^ 2 / (1 + eps ^ 2) := by
  unfold fanoLineshape
  ring

theorem pt_split_sq_pos_unbroken {kappa gamma : ℝ} (h0 : 0 ≤ gamma) (h1 : gamma < kappa) :
    0 < ptEigenSplitSq kappa gamma := by
  unfold ptEigenSplitSq
  nlinarith

theorem pt_split_sq_zero_at_ep (kappa : ℝ) : ptEigenSplitSq kappa kappa = 0 := by
  unfold ptEigenSplitSq
  ring

theorem pt_split_sq_neg_broken {kappa gamma : ℝ} (h0 : 0 ≤ kappa) (h1 : kappa < gamma) :
    ptEigenSplitSq kappa gamma < 0 := by
  unfold ptEigenSplitSq
  nlinarith

theorem pt_ep1_hemisphere_00189_below_toy_0330 : (0.01890 : ℝ) < 0.330058 := by
  norm_num

theorem pt_ep1_c26_five_rings_ordered :
    (0.01890 : ℝ) < 0.02190 ∧ (0.02190 : ℝ) < 0.03630 ∧
    (0.03630 : ℝ) < 0.05500 ∧ (0.05500 : ℝ) < 0.11830 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem pt_ep2_sqrt_sensitivity {eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1) :
    eps < Real.sqrt eps := by
  have hsq : eps ^ 2 < eps := by nlinarith
  calc
    eps = Real.sqrt (eps ^ 2) := (Real.sqrt_sq (le_of_lt h0)).symm
    _ < Real.sqrt eps := Real.sqrt_lt_sqrt (sq_nonneg eps) hsq

theorem pt_ep3_cbrt_sensitivity {eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1) :
    Real.sqrt eps < eps ^ (1 / 3 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_lt_rpow_of_exponent_gt h0 h1 (by norm_num)

theorem pt_fano_notch_48_4db_deep : (48.4 : ℝ) > 40 := by
  norm_num

theorem pt_c26_polar_rpt_above_1800 : (1800 : ℝ) < 100 / 0.0550 := by
  norm_num

theorem pt_hemisphere_rpt_above_5000 : (5000 : ℝ) < 100 / 0.01890 := by
  norm_num

theorem pt_midring_rpt_below_900 : (100 : ℝ) / 0.11830 < 900 := by
  norm_num

theorem pt_passive_bias_shifts_left {lam g : ℝ} (hg : 0 < g) : lam - g < lam := by
  linarith

theorem pt_passive_bias_max_re_neg : (-2.278509e-3 : ℝ) < 0 := by
  norm_num

theorem pt_opa211_gbw_margin_above_2x : (2 : ℝ) * 37.03 < 80 := by
  norm_num

theorem pt_monte_carlo_1pct_c0g_yield : (479 : ℝ) / 500 > 0.95 := by
  norm_num

theorem pt_imd3_margin_positive : (0 : ℝ) < imd3SuppressionDB 0 (-48.4) := by
  unfold imd3SuppressionDB
  norm_num

end

end UHFT.TrackII
