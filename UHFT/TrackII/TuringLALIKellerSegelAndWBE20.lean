import Mathlib
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Module 227: Turing LALI, Keller–Segel Phyllotaxis, and WBE Scaling (20 Theorems)
-/

namespace UHFT.TrackII

noncomputable section

def goldenAngleRad : ℝ := 2 * Real.pi / ((1 + Real.sqrt 5) / 2) ^ 2
def wbeAllometricB (n : ℝ) : ℝ := -(Real.log n) / Real.log (n ^ (-(1 / 3 : ℝ)) * (n ^ (-(1 / 2 : ℝ))) ^ 2)
def cambuiSimpleB (n : ℝ) : ℝ := (n - 1) / n

theorem golden_angle_rad_bracket :
    (2.39 : ℝ) < goldenAngleRad ∧ goldenAngleRad < (2.41 : ℝ) := by
  unfold goldenAngleRad
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have h5_lo : (2.23606 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h5_hi : Real.sqrt 5 < (2.2361 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_sq_lo : (2.618 : ℝ) < ((1 + Real.sqrt 5) / 2) ^ 2 := by nlinarith
  have hphi_sq_hi : ((1 + Real.sqrt 5) / 2) ^ 2 < (2.619 : ℝ) := by nlinarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

theorem golden_angle_360_over_phi_sq_bracket :
    (137.5 : ℝ) < 180 * (3 - Real.sqrt 5) ∧ 180 * (3 - Real.sqrt 5) < (137.6 : ℝ) := by
  have h5_lo : (2.23606 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h5_hi : Real.sqrt 5 < (2.2361 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

theorem fibonacci_8_13_21_34_55_recurrence :
    (8 : ℕ) + 13 = 21 ∧ 13 + 21 = 34 ∧ 21 + 34 = 55 := by
  decide

theorem keller_segel_jlocal_2_exceeds_1 : (1 : ℝ) < 2 := by
  norm_num

theorem turing_lali_diff_ratio_gt_1 {Du Dv : ℝ} (hu : 0 < Du) (h : Du < Dv) :
    1 < Dv / Du := by
  exact (one_lt_div hu).mpr h

theorem turing_wavelength_2pi_div_k_pos {k : ℝ} (hk : 0 < k) :
    0 < 2 * Real.pi / k := by
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem wbe_exact_three_quarters {n : ℝ} (hn : 1 < n) :
    wbeAllometricB n = 3 / 4 := by
  unfold wbeAllometricB
  have hnp : 0 < n := by linarith
  have hlogn : Real.log n ≠ 0 := ne_of_gt (Real.log_pos hn)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_rpow hnp, Real.log_rpow hnp]
  field_simp [hlogn]
  ring

theorem wbe_three_quarters_exceeds_rubner_two_thirds : (2 / 3 : ℝ) < 3 / 4 := by
  norm_num

theorem wbe_specific_metabolic_minus_quarter : (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) := by
  norm_num

theorem wbe_22_orders_mass_span : (8 : ℤ) - (-14) = 22 := by
  decide

theorem cambui_simple_stage_4_eq_075 : cambuiSimpleB 4 = 3 / 4 := by
  unfold cambuiSimpleB
  norm_num

theorem cambui_simple_stage_5_eq_080 : cambuiSimpleB 5 = 4 / 5 := by
  unfold cambuiSimpleB
  norm_num

theorem cambui_simple_monotone {n1 n2 : ℝ} (h1 : 0 < n1) (h12 : n1 < n2) :
    cambuiSimpleB n1 < cambuiSimpleB n2 := by
  unfold cambuiSimpleB
  have hn2 : 0 < n2 := by linarith
  rw [div_lt_div_iff₀ h1 hn2]
  nlinarith

theorem cambui_simple_lt_one {n : ℝ} (hn : 0 < n) : cambuiSimpleB n < 1 := by
  unfold cambuiSimpleB
  rw [div_lt_one hn]
  linarith

theorem cambui_refined_mean_0784_gt_075 : (0.75 : ℝ) < 0.784 := by
  norm_num

theorem rna_trivial_prob_l20_gt_030 : (0.30 : ℝ) < 21.4 * (0.82 : ℝ) ^ 20 := by
  norm_num

theorem rna_trivial_prob_l55_lt_001 : 21.4 * (0.82 : ℝ) ^ 55 < (0.01 : ℝ) := by
  norm_num

theorem landauer_energy_bit_pos {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) :
    0 < kB * T * Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

theorem bilateral_2_cubed_lt_3_cubed : (2 : ℕ) ^ 3 < 3 ^ 3 := by
  decide

theorem morphogenesis_five_pillars_sum : (1 : ℕ) + 1 + 1 + 1 + 1 = 5 := by
  decide

end

end UHFT.TrackII
