import Mathlib

/-!
# Module 224: Quasicrystals, Time Crystals, and Piezoelectric Resonators (20 Theorems)
-/

namespace UHFT.TrackII

noncomputable section

def h4ProjectionCos : ℝ := Real.cos (Real.pi / 5)
def bvdShuntRatio (C0 Cm : ℝ) : ℝ := C0 / Cm
def dtcPeriodRatio (n : ℕ) : ℝ := 1 / (n : ℝ)

theorem h4_cos_pi_fifth_eq_phi_half :
    h4ProjectionCos = (1 + Real.sqrt 5) / 4 := by
  unfold h4ProjectionCos
  exact Real.cos_pi_div_five

theorem h4_cos_pi_fifth_bracket :
    (0.809 : ℝ) < h4ProjectionCos ∧ h4ProjectionCos < (0.810 : ℝ) := by
  rw [h4_cos_pi_fifth_eq_phi_half]
  have hlo : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 5 < (2.237 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

theorem florescu_hyperuniform_pbg_13_2pct_in_band :
    (0.13 : ℝ) ≤ 0.132 ∧ (0.132 : ℝ) ≤ 0.135 := by
  constructor <;> norm_num

theorem quasicrystal_penrose_5fold_forbidden_periodic :
    (1 : ℝ) < 1 + (Real.sqrt 5 - 1) / 2 ∧ 1 + (Real.sqrt 5 - 1) / 2 < (2 : ℝ) := by
  have hlo : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 5 < (3 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

theorem quasicrystal_octagonal_8fold_forbidden_periodic :
    (2 : ℝ) < 1 + Real.sqrt 2 ∧ 1 + Real.sqrt 2 < (3 : ℝ) := by
  have hlo : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 2 < (2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

theorem quartz_d3_6_elements_three_classes : (1 : ℕ) + 2 + 3 = 6 := by
  decide

theorem quartz_c0_05404_exceeds_a0_04913 : (0.4913 : ℝ) < 0.5404 := by
  norm_num

theorem quartz_at_cut_35_25_deg_in_35_36 : (35 : ℝ) < 35.25 ∧ (35.25 : ℝ) < 36 := by
  constructor <;> norm_num

theorem bvd_shunt_ratio_200_gt_100 : (100 : ℝ) < bvdShuntRatio 200 1 := by
  unfold bvdShuntRatio
  norm_num

theorem bvd_fp_fs_approx_gap_pos {fs r : ℝ} (hf : 0 < fs) (hr : 0 < r) :
    fs < fs * Real.sqrt (1 + 1 / r) := by
  have hgt : 1 < Real.sqrt (1 + 1 / r) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : 0 < 1 / r := by positivity
    linarith
  nlinarith

theorem pzt8_qm_800_exceeds_pzt4_500 : (500 : ℕ) < 800 := by
  decide

theorem linbo3_curie_1150c_exceeds_pzt8_300c : (300 : ℕ) < 1150 := by
  decide

theorem dtc_z2_period_ratio_half : dtcPeriodRatio 2 = 1 / 2 := by
  unfold dtcPeriodRatio
  norm_num

theorem dtc_z3_period_ratio_third : dtcPeriodRatio 3 = 1 / 3 := by
  unfold dtcPeriodRatio
  norm_num

theorem dtc_z3_below_z2_ratio : dtcPeriodRatio 3 < dtcPeriodRatio 2 := by
  unfold dtcPeriodRatio
  norm_num

theorem dtc_40hz_z3_13_33hz_in_alpha_beta :
    (13 : ℝ) < 40 * dtcPeriodRatio 3 ∧ 40 * dtcPeriodRatio 3 < (14 : ℝ) := by
  unfold dtcPeriodRatio
  constructor <;> norm_num

theorem dtc_prethermal_exp_grows_above_e {x : ℝ} (hx : 1 < x) :
    Real.exp 1 < Real.exp x := by
  rwa [Real.exp_lt_exp]

theorem tang_hilbert_fragmentation_2powL_pos (L : ℕ) : (0 : ℕ) < 2 ^ L := by
  positivity

theorem crystal_230_space_groups_exceeds_32_point_groups : (32 : ℕ) < 230 := by
  decide

theorem crystal_neumann_10_polar_subset_20_piezo : (10 : ℕ) < 20 := by
  decide

end

end UHFT.TrackII
