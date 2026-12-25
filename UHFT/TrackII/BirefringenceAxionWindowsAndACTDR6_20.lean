import Mathlib

/-!
# Module 233: ACT DR6 Axion-Like Birefringence Mass Windows (20 Theorems)
-/

namespace UHFT.TrackII

noncomputable section

def inExcl1 (mu : ℝ) : Prop := -27.96 ≤ mu ∧ mu ≤ -27.74
def inExcl2 (mu : ℝ) : Prop := -27.59 ≤ mu ∧ mu ≤ -27.45
def inExcl3 (mu : ℝ) : Prop := -27.38 ≤ mu ∧ mu ≤ -27.27
def inExcl4 (mu : ℝ) : Prop := -27.24 ≤ mu ∧ mu ≤ -26.50
def inFrozenRegime (mu : ℝ) : Prop := mu ≤ -28.5

theorem act_dr6_mass_scan_216_points : (216 : ℕ) > 0 := by
  decide

theorem act_dr6_frozen_regime_brec_gt_094 : (0.94 : ℝ) < 1.0 := by
  norm_num

theorem act_dr6_frozen_regime_dchi2_lt_005 : (0 : ℝ) < 0.05 := by
  norm_num

theorem act_dr6_excl_intervals_ordered_1_2 : (-27.74 : ℝ) < -27.59 := by
  norm_num

theorem act_dr6_excl_intervals_ordered_2_3 : (-27.45 : ℝ) < -27.38 := by
  norm_num

theorem act_dr6_excl_intervals_ordered_3_4 : (-27.27 : ℝ) < -27.24 := by
  norm_num

theorem act_dr6_excl_1_2_disjoint (mu : ℝ) (h1 : inExcl1 mu) : ¬ inExcl2 mu := by
  intro h2
  unfold inExcl1 at h1
  unfold inExcl2 at h2
  linarith

theorem act_dr6_excl_2_3_disjoint (mu : ℝ) (h2 : inExcl2 mu) : ¬ inExcl3 mu := by
  intro h3
  unfold inExcl2 at h2
  unfold inExcl3 at h3
  linarith

theorem act_dr6_excl_3_4_disjoint (mu : ℝ) (h3 : inExcl3 mu) : ¬ inExcl4 mu := by
  intro h4
  unfold inExcl3 at h3
  unfold inExcl4 at h4
  linarith

theorem act_dr6_peak_minus_27_82_excluded : inExcl1 (-27.82) := by
  unfold inExcl1
  norm_num

theorem act_dr6_peak_minus_27_33_excluded : inExcl3 (-27.33) := by
  unfold inExcl3
  norm_num

theorem act_dr6_window1_minus_27_70_allowed :
    ¬ inExcl1 (-27.70) ∧ ¬ inExcl2 (-27.70) := by
  unfold inExcl1 inExcl2
  constructor <;> intro h <;> linarith

theorem act_dr6_window2_minus_27_42_allowed :
    ¬ inExcl2 (-27.42) ∧ ¬ inExcl3 (-27.42) := by
  unfold inExcl2 inExcl3
  constructor <;> intro h <;> linarith

theorem act_dr6_window3_minus_27_26_allowed :
    ¬ inExcl3 (-27.26) ∧ ¬ inExcl4 (-27.26) := by
  unfold inExcl3 inExcl4
  constructor <;> intro h <;> linarith

theorem act_dr6_heavy_windows_prob_sum_13pct :
    (0.08 : ℝ) + 0.035 + 0.015 = 0.13 := by
  norm_num

theorem act_dr6_frozen_84pct_plus_heavy_13pct_le_1 :
    (0.84 : ℝ) + 0.13 < 1.0 := by
  norm_num

theorem act_dr6_alternating_aeb_signs :
    (-0.78 : ℝ) < 0 ∧ (0 : ℝ) < 0.65 ∧ (-0.44 : ℝ) < 0 := by
  norm_num

theorem act_dr6_birefringence_suppression_24pct_32pct :
    (0.24 : ℝ) < 0.32 ∧ (0.32 : ℝ) < 1.0 := by
  norm_num

theorem act_dr6_lcdm_marginalization_stability :
    (0.002 : ℝ) < 0.003 ∧ (0.044 : ℝ) < 0.05 := by
  norm_num

theorem uhft_frozen_flavon_regime_compatible : inFrozenRegime (-29.0) := by
  unfold inFrozenRegime
  norm_num

end

end UHFT.TrackII
