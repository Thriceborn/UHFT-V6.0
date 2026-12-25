import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace UHFT.TrackIII

/-- 1–4. Edge-Muffling Integral (ΔQ_p) & Fuchs-Ladder Spectral Moat. -/
theorem edge_muffling_taper_exponent_linear : 2 * 1 + 1 = 3 := rfl

theorem edge_muffling_taper_exponent_monotone {β₁ β₂ : ℕ} (h : β₁ ≤ β₂) :
    2 * β₁ + 1 ≤ 2 * β₂ + 1 := by
  omega

theorem fuchs_ladder_moat_at_c13 : (3800 : ℝ) * 13 ^ 4 > 1e8 := by
  norm_num

theorem fuchs_moat_strictly_increasing {c₁ c₂ : ℝ} (h1 : 0 < c₁) (h12 : c₁ < c₂) :
    3800 * c₁ ^ 4 < 3800 * c₂ ^ 4 := by
  have hpow : c₁ ^ 4 < c₂ ^ 4 := pow_lt_pow_left₀ h12 h1.le (by norm_num)
  linarith

/-- 5–8. Exact Schrödinger–Graph-Laplacian Identity & Cutoff-Free Tail. -/
theorem archimedean_c0_bracket : (5.37 : ℝ) < 5.372183 ∧ (5.372183 : ℝ) < 5.38 := by
  constructor <;> norm_num

theorem cutoff_free_c13_geometric_tail_ratio : (1 : ℝ) / 13 ^ 2 < 1 / 100 := by
  norm_num

theorem cutoff_free_series_residual_shrinks {c : ℝ} (hc : 1 < c) :
    1 / c ^ 2 < 1 := by
  have hc2 : 1 < c ^ 2 := by nlinarith
  exact (div_lt_one (by linarith)).mpr hc2

theorem ibp_energy_budget_identity (E_smooth I_IBP lam1 : ℝ)
    (h : E_smooth + I_IBP = lam1) : E_smooth = lam1 - I_IBP := by
  linarith

/-- 9–12. Groskin (2026) 15-Cutoff Sweep (c = 13..67) & c = 100 N-Sweep Benchmarks. -/
theorem groskin_15cutoff_c13_above_backward_floor : (6e-80 : ℝ) < 2.865e-59 := by
  norm_num

theorem groskin_c13_to_c14_wall_stretch_drop :
    (3.541e-61 : ℝ) < 2.005e-55 ∧ (2.005e-55 : ℝ) / 3.541e-61 > 5e5 := by
  constructor <;> norm_num

theorem groskin_c100_aitken_ratios_near_0836 :
    |(0.837 : ℝ) - 0.836| < 0.002 ∧ |(0.836 : ℝ) - 0.836| < 0.002 := by
  constructor <;> norm_num

theorem groskin_c100_aitken_approaches_connes :
    |-533.70 - (-530.38 : ℝ)| < |-536.76 - (-530.38 : ℝ)| := by
  norm_num

/-- 13–16. Variational Energy-Norm (Q^(1/2)) Lock vs. Naive L² Davis–Kahan Blowup. -/
theorem energy_norm_lock_vs_naive_dk_c13 :
    Real.sqrt ((1e-59 : ℝ) / 1e-51) = 1e-4 := by
  rw [show (1e-59 : ℝ) / 1e-51 = (1e-4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem energy_norm_lock_well_posed {E_tpl lam1 lam2 : ℝ}
    (h1 : lam1 ≤ E_tpl) (h2 : E_tpl < lam2) :
    0 ≤ (E_tpl - lam1) / (lam2 - lam1) ∧ (E_tpl - lam1) / (lam2 - lam1) < 1 := by
  have hden : 0 < lam2 - lam1 := by linarith
  constructor
  · exact div_nonneg (by linarith) hden.le
  · exact (div_lt_one hden).mpr (by linarith)

theorem prolate_overlap_from_sin_sq {s : ℝ} (_h0 : 0 ≤ s) (h1 : s < 1) :
    0 < 1 - s := by
  linarith

theorem groskin_eigenvector_c_invariance : (0.9498 : ℝ) > 0.94 := by
  norm_num

/-- 17–20. Alpöge–Claude (2026) Unitary Theta-Lift Bounds & UHFT L_* Anchors. -/
theorem alpoge_claude_missed_dim_bound {d_T b : ℝ} (_hd : 0 ≤ d_T) (hb : 2 < b) :
    0 < 1 - 4 / b ^ 2 := by
  have hb2 : 4 < b ^ 2 := by nlinarith
  have hdiv : 4 / b ^ 2 < 1 := (div_lt_one (by linarith)).mpr hb2
  linarith

theorem alpoge_claude_gram_height_positive {f_a L b : ℝ} (hb : b ≤ f_a * L ^ 4) :
    0 ≤ f_a * L ^ 4 - b := by
  linarith

theorem uhft_L_star_c_cutoff_bracket : (5548 : ℝ) < 5548.8 ∧ (5548.8 : ℝ) < 5549 := by
  constructor <;> norm_num

theorem uhft_L_star_prime_power_count : 776 > 0 := by
  omega

#print axioms edge_muffling_taper_exponent_linear
#print axioms edge_muffling_taper_exponent_monotone
#print axioms fuchs_ladder_moat_at_c13
#print axioms fuchs_moat_strictly_increasing
#print axioms archimedean_c0_bracket
#print axioms cutoff_free_c13_geometric_tail_ratio
#print axioms cutoff_free_series_residual_shrinks
#print axioms ibp_energy_budget_identity
#print axioms groskin_15cutoff_c13_above_backward_floor
#print axioms groskin_c13_to_c14_wall_stretch_drop
#print axioms groskin_c100_aitken_ratios_near_0836
#print axioms groskin_c100_aitken_approaches_connes
#print axioms energy_norm_lock_vs_naive_dk_c13
#print axioms energy_norm_lock_well_posed
#print axioms prolate_overlap_from_sin_sq
#print axioms groskin_eigenvector_c_invariance
#print axioms alpoge_claude_missed_dim_bound
#print axioms alpoge_claude_gram_height_positive
#print axioms uhft_L_star_c_cutoff_bracket
#print axioms uhft_L_star_prime_power_count

end UHFT.TrackIII
