import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace UHFT.TrackI

/-- 1–4. Continuous Adelic rung spacing & logarithmic linearity: ln(ε^n M_* / M_*) / ln(ε) = n. -/
theorem adelic_rung_log_index {ε M_star : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hM : 0 < M_star) (n : ℕ) :
    Real.log (ε ^ n * M_star / M_star) / Real.log ε = n := by
  rw [mul_div_cancel_right₀ _ hM.ne', Real.log_pow]
  have hlog : Real.log ε ≠ 0 := (Real.log_neg hε0 hε1).ne
  field_simp [hlog]

theorem adelic_alpha_scale_identity {x : ℝ} : (Real.exp (-x))⁻¹ = Real.exp x := by
  rw [Real.exp_neg, inv_inv]

theorem adelic_scale_product_eq_one {ε : ℝ} (hε : ε ≠ 0) : ε * ε⁻¹ = 1 :=
  mul_inv_cancel₀ hε

theorem adelic_hierarchy_monotone_in_gap {ν₁ ν₁' : ℝ} (h0 : 0 < ν₁) (h : ν₁ < ν₁') :
    Real.exp (-2 * Real.pi / (3 * ν₁)) < Real.exp (-2 * Real.pi / (3 * ν₁')) := by
  apply Real.exp_lt_exp.mpr
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdiv : 2 * Real.pi / (3 * ν₁') < 2 * Real.pi / (3 * ν₁) :=
    div_lt_div_of_pos_left hpi (by positivity) (by linarith)
  linarith [show -2 * Real.pi / (3 * ν₁) = -(2 * Real.pi / (3 * ν₁)) by ring,
            show -2 * Real.pi / (3 * ν₁') = -(2 * Real.pi / (3 * ν₁')) by ring]

/-- 5–8. Twin-top mass window (M_* = 3.269e16 GeV, ε ∈ (0.013424, 0.013425)) → m_twin ∈ (2567, 2571) GeV. -/
theorem twin_top_mass_window {ε : ℝ} (hlo : (0.013424 : ℝ) < ε) (hhi : ε < (0.013425 : ℝ)) :
    (2567 : ℝ) < ε ^ 7 * 3.269e16 ∧ ε ^ 7 * 3.269e16 < (2571 : ℝ) := by
  have hpow_lo : (0.013424 : ℝ) ^ 7 < ε ^ 7 :=
    pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
  have hpow_hi : ε ^ 7 < (0.013425 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ hhi (by linarith) (by norm_num)
  constructor <;> nlinarith

theorem twin_top_above_2_5_tev {m_twin : ℝ} (h : (2567 : ℝ) < m_twin) : (2500 : ℝ) < m_twin := by
  linarith

theorem ewsb_fine_tuning_collapse_24_orders :
    ((1e16 : ℝ) / 2568.7) ^ 2 > 1e25 := by
  norm_num

theorem twin_top_f_scale_ratio {v f : ℝ} (hv : 0 < v) (hf : v < f) :
    0 < (v / f) ^ 2 ∧ (v / f) ^ 2 < 1 := by
  have hpos : 0 < v / f := div_pos hv (by linarith)
  have hlt : v / f < 1 := (div_lt_one (by linarith)).mpr hf
  exact ⟨sq_pos_of_pos hpos, by nlinarith⟩

/-- 9–12. MCHM5 Higgs coupling modifiers: κ_V = √(1 - ξ) and κ_f = (1 - 2ξ) / √(1 - ξ). -/
theorem mchm5_kappa_V_sq_exact {ξ : ℝ} (hξ : ξ < 1) :
    (Real.sqrt (1 - ξ)) ^ 2 = 1 - ξ :=
  Real.sq_sqrt (by linarith)

theorem mchm5_kappa_V_lt_one {ξ : ℝ} (h0 : 0 < ξ) (_h1 : ξ < 1) :
    Real.sqrt (1 - ξ) < 1 := by
  rw [Real.sqrt_lt' (by norm_num)]
  linarith

theorem mchm5_kappa_f_lt_kappa_V {ξ : ℝ} (h0 : 0 < ξ) (_h1 : ξ < 1 / 2) :
    (1 - 2 * ξ) / Real.sqrt (1 - ξ) < Real.sqrt (1 - ξ) := by
  have hpos : 0 < Real.sqrt (1 - ξ) := Real.sqrt_pos.mpr (by linarith)
  rw [div_lt_iff₀ hpos, ← sq, Real.sq_sqrt (by linarith)]
  linarith

theorem mchm5_fermion_vs_vector_shift_ratio {ξ : ℝ} (h0 : 0 < ξ) (_h1 : ξ < 1) :
    (1 - (1 - 2 * ξ)) / (1 - (1 - ξ)) = 2 := by
  have hne : 1 - (1 - ξ) ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- 13–16. Nonlocal scale M_* vs. Planck scale M_Pl and proton-decay suppression M_*^4. -/
theorem nonlocal_scale_below_planck : (3.269e16 : ℝ) < 1.22e19 := by norm_num

theorem planck_to_mstar_ratio_gt_370 : (1.22e19 : ℝ) / 3.269e16 > 370 := by norm_num

theorem gut_proton_lifetime_quartic_scaling {M₁ M₂ : ℝ} (h1 : 0 < M₁) (h12 : M₁ < M₂) :
    M₁ ^ 4 < M₂ ^ 4 :=
  pow_lt_pow_left₀ h12 h1.le (by norm_num)

theorem gut_scale_alpha_inv_pos_lift : (38.00 : ℝ) < 44.0264 := by norm_num

/-- 17–20. Continuous n_eff interpolation & Bombieri–Weil physical cutoff L_* = 4π / (3ν₁). -/
theorem bombieri_weil_cutoff_bracket {ν₁ : ℝ} (hlo : (0.48586307 : ℝ) < ν₁) (hhi : ν₁ < (0.48586308 : ℝ)) :
    (8.6213 : ℝ) < 4 * Real.pi / (3 * ν₁) ∧ 4 * Real.pi / (3 * ν₁) < (8.6214 : ℝ) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  constructor
  · have hdiv : 4 * (3.141592 : ℝ) / (3 * 0.48586308) < 4 * Real.pi / (3 * ν₁) :=
      div_lt_div₀ (by linarith) (by linarith) (by positivity) (by positivity)
    linarith [hdiv, show (8.6213 : ℝ) < 4 * (3.141592 : ℝ) / (3 * 0.48586308) by norm_num]
  · have hdiv : 4 * Real.pi / (3 * ν₁) < 4 * (3.141593 : ℝ) / (3 * 0.48586307) :=
      div_lt_div₀ (by linarith) (by linarith) (by positivity) (by positivity)
    linarith [hdiv, show 4 * (3.141593 : ℝ) / (3 * 0.48586307) < (8.6214 : ℝ) by norm_num]

theorem bombieri_weil_c_star_from_Lstar {L_star : ℝ} (hlo : (8.6213 : ℝ) < L_star) (hhi : L_star < (8.6214 : ℝ)) :
    (4.3106 : ℝ) < L_star / 2 ∧ L_star / 2 < (4.3107 : ℝ) := by
  constructor <;> linarith

theorem adelic_baryon_scale_factor_pos {ε : ℝ} (hε : 0 < ε) : 0 < ε ^ 7 := by positivity

theorem adelic_cutoff_inverts_nu1 {ν₁ : ℝ} (_hν : 0 < ν₁) :
    Real.exp (-2 * Real.pi / (3 * ν₁)) = Real.exp (-(4 * Real.pi / (3 * ν₁)) / 2) := by
  congr 1
  ring

#print axioms adelic_rung_log_index
#print axioms adelic_alpha_scale_identity
#print axioms adelic_scale_product_eq_one
#print axioms adelic_hierarchy_monotone_in_gap
#print axioms twin_top_mass_window
#print axioms twin_top_above_2_5_tev
#print axioms ewsb_fine_tuning_collapse_24_orders
#print axioms twin_top_f_scale_ratio
#print axioms mchm5_kappa_V_sq_exact
#print axioms mchm5_kappa_V_lt_one
#print axioms mchm5_kappa_f_lt_kappa_V
#print axioms mchm5_fermion_vs_vector_shift_ratio
#print axioms nonlocal_scale_below_planck
#print axioms planck_to_mstar_ratio_gt_370
#print axioms gut_proton_lifetime_quartic_scaling
#print axioms gut_scale_alpha_inv_pos_lift
#print axioms bombieri_weil_cutoff_bracket
#print axioms bombieri_weil_c_star_from_Lstar
#print axioms adelic_baryon_scale_factor_pos
#print axioms adelic_cutoff_inverts_nu1

end UHFT.TrackI
