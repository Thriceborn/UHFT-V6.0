import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational

namespace UHFT.TrackII
noncomputable section

/-- Relative photonic band gap width Δω / ω_mid. -/
def relativeBandGap (wTop wBot : ℝ) : ℝ := 2 * (wTop - wBot) / (wTop + wBot)

/-- First Brillouin/pseudo-Bragg zone edge k_B = k_min / 2. -/
def braggCutoff (kMin : ℝ) : ℝ := kMin / 2

/-- Dielectric permittivity contrast ratio ε_A / ε_B. -/
def dielectricContrast (epsA epsB : ℝ) : ℝ := epsA / epsB

/-- Stealthy hyperuniformity parameter χ ∈ (0, 1). -/
def stealthyHyperuniformBound (chi : ℝ) : Prop := 0 < chi ∧ chi < 1

/-- 5-fold rotational symmetry angle 72° = 2π/5. -/
def penrose5FoldAngleRad : ℝ := 2 * Real.pi / 5

/-- 10-fold rotational symmetry angle 36° = π/5. -/
def decagonal10FoldAngleRad : ℝ := Real.pi / 5

theorem relative_band_gap_pos {wTop wBot : ℝ} (hBot : 0 < wBot) (hOrder : wBot < wTop) :
    0 < relativeBandGap wTop wBot := by
  unfold relativeBandGap
  have h1 : 0 < 2 * (wTop - wBot) := by linarith
  have h2 : 0 < wTop + wBot := by linarith
  exact div_pos h1 h2

theorem relative_band_gap_lt_two {wTop wBot : ℝ} (hBot : 0 < wBot) (hOrder : wBot < wTop) :
    relativeBandGap wTop wBot < 2 := by
  unfold relativeBandGap
  have hsum : 0 < wTop + wBot := by linarith
  rw [div_lt_iff₀ hsum]
  linarith

theorem relative_band_gap_scale_invariant {wTop wBot s : ℝ} (hs : s ≠ 0) :
    relativeBandGap (s * wTop) (s * wBot) = relativeBandGap wTop wBot := by
  unfold relativeBandGap
  have h1 : 2 * (s * wTop - s * wBot) = s * (2 * (wTop - wBot)) := by ring
  have h2 : s * wTop + s * wBot = s * (wTop + wBot) := by ring
  rw [h1, h2, mul_div_mul_left _ _ hs]

theorem relative_band_gap_monotone_top {wTop1 wTop2 wBot : ℝ}
    (hBot : 0 < wBot) (h1 : wBot < wTop1) (h12 : wTop1 < wTop2) :
    relativeBandGap wTop1 wBot < relativeBandGap wTop2 wBot := by
  unfold relativeBandGap
  have hs1 : 0 < wTop1 + wBot := by linarith
  have hs2 : 0 < wTop2 + wBot := by linarith
  rw [div_lt_div_iff₀ hs1 hs2]
  nlinarith

theorem bragg_cutoff_pos {kMin : ℝ} (hk : 0 < kMin) : 0 < braggCutoff kMin := by
  unfold braggCutoff
  linarith

theorem bragg_cutoff_half {kMin : ℝ} : 2 * braggCutoff kMin = kMin := by
  unfold braggCutoff
  ring

theorem dielectric_contrast_gt_one {epsA epsB : ℝ} (hB : 0 < epsB) (hAB : epsB < epsA) :
    1 < dielectricContrast epsA epsB := by
  unfold dielectricContrast
  exact (one_lt_div hB).mpr hAB

theorem silicon_air_contrast_gt_eleven :
    (11 : ℝ) < dielectricContrast 11.9 1.0 := by
  norm_num [dielectricContrast]

theorem complete_gap_intersection_nonempty {tmBot tmTop teBot teTop : ℝ}
    (h1 : tmBot < teTop) (h2 : teBot < tmTop) (hTM : tmBot < tmTop) (hTE : teBot < teTop) :
    max tmBot teBot < min tmTop teTop := by
  exact lt_min (max_lt hTM h2) (max_lt h1 hTE)

theorem complete_gap_subset_tm {tmBot tmTop teBot teTop : ℝ}
    (h : max tmBot teBot < min tmTop teTop) :
    tmBot ≤ max tmBot teBot ∧ min tmTop teTop ≤ tmTop := by
  exact ⟨le_max_left _ _, min_le_left _ _⟩

theorem complete_gap_subset_te {tmBot tmTop teBot teTop : ℝ}
    (h : max tmBot teBot < min tmTop teTop) :
    teBot ≤ max tmBot teBot ∧ min tmTop teTop ≤ teTop := by
  exact ⟨le_max_right _ _, min_le_right _ _⟩

theorem stealthy_chi_bounds {chi : ℝ} (h : stealthyHyperuniformBound chi) :
    0 < chi ∧ chi < 1 := h

theorem penrose_angle_twice_decagonal :
    penrose5FoldAngleRad = 2 * decagonal10FoldAngleRad := by
  unfold penrose5FoldAngleRad decagonal10FoldAngleRad
  ring

theorem fivefold_sum_is_two_pi : 5 * penrose5FoldAngleRad = 2 * Real.pi := by
  unfold penrose5FoldAngleRad
  ring

theorem tenfold_sum_is_two_pi : 10 * decagonal10FoldAngleRad = 2 * Real.pi := by
  unfold decagonal10FoldAngleRad
  ring

theorem penrose_cos_72_eq_golden_inv_half :
    2 * Real.cos penrose5FoldAngleRad = (Real.sqrt 5 - 1) / 2 := by
  unfold penrose5FoldAngleRad
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring]
  rw [Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem decagonal_cos_36_eq_golden_half :
    2 * Real.cos decagonal10FoldAngleRad = (1 + Real.sqrt 5) / 2 := by
  unfold decagonal10FoldAngleRad
  rw [Real.cos_pi_div_five]
  ring

theorem fivefold_forbidden_by_crystallographic_trace :
    ∀ n : ℤ, 2 * Real.cos penrose5FoldAngleRad ≠ (n : ℝ) := by
  intro n h
  rw [penrose_cos_72_eq_golden_inv_half] at h
  have h5 : Real.sqrt 5 = ((2 * n + 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  exact (Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)).ne_int (2 * n + 1) h5

theorem hyperuniform_structure_factor_vanishes_at_zero {alpha C : ℝ} (ha : 0 < alpha) :
    C * (0 : ℝ) ^ alpha = 0 := by
  rw [Real.zero_rpow (ne_of_gt ha)]
  ring

theorem complete_gap_width_le_tm_width {tmBot tmTop teBot teTop : ℝ}
    (h : max tmBot teBot < min tmTop teTop) :
    min tmTop teTop - max tmBot teBot ≤ tmTop - tmBot := by
  have h1 : tmBot ≤ max tmBot teBot := le_max_left _ _
  have h2 : min tmTop teTop ≤ tmTop := min_le_left _ _
  linarith

end
end UHFT.TrackII
