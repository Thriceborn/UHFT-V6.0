import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace UHFT.TrackI

/-- 1–4. PT-symmetric 2×2 dimer discriminant Δ = κ² - g²:
       unbroken PT phase (g < κ), EP₁ coalescence (g = κ), broken PT phase (g > κ),
       and squared eigenvalue splitting 4(κ² - g²) for 0 ≤ κ² - g². -/
theorem pt_unbroken_discriminant_pos {κ g : ℝ} (_hκ : 0 ≤ κ) (hg : 0 ≤ g) (h : g < κ) :
    0 < κ ^ 2 - g ^ 2 := by
  nlinarith

theorem pt_ep1_coalescence_zero {κ g : ℝ} (h : g = κ) :
    κ ^ 2 - g ^ 2 = 0 := by
  subst h
  ring

theorem pt_broken_discriminant_neg {κ g : ℝ} (hκ : 0 ≤ κ) (_hg : 0 ≤ g) (h : κ < g) :
    κ ^ 2 - g ^ 2 < 0 := by
  nlinarith

theorem pt_splitting_sq_identity {κ g : ℝ} (h : 0 ≤ κ ^ 2 - g ^ 2) :
    (2 * Real.sqrt (κ ^ 2 - g ^ 2)) ^ 2 = 4 * (κ ^ 2 - g ^ 2) := by
  rw [mul_pow, Real.sq_sqrt h]
  ring

/-- 5–8. C₂₆(D₃ₕ) EP₁ threshold ratios & OPA211/AD8065 GBW headroom bounds. -/
theorem c26_ep1_mid_to_hem_ratio_gt_6 : (0.1183 : ℝ) / 0.0189 > 6.2 := by
  norm_num

theorem c26_ep1_polar_to_hem_ratio_gt_2_9 : (0.0550 : ℝ) / 0.0189 > 2.9 := by
  norm_num

theorem opa211_gbw_headroom_over_4_24mhz : (18.0e6 : ℝ) / 4.24e6 > 4.2 := by
  norm_num

theorem ad8065_gbw_headroom_over_4_24mhz : (145.0e6 : ℝ) / 4.24e6 > 34.0 := by
  norm_num

/-- 9–12. Weyl spectral shift, gap invariance, and trace additivity on L₂₆ + 2 g_b I. -/
theorem weyl_bridge_shift_strict {ν gb : ℝ} (hgb : 0 < gb) : ν < ν + 2 * gb := by
  linarith

theorem weyl_bridge_gap_invariant (ν₁ ν₂ gb : ℝ) : (ν₂ + 2 * gb) - (ν₁ + 2 * gb) = ν₂ - ν₁ := by
  ring

theorem weyl_bridge_c26_trace (gb : ℝ) : (78 : ℝ) + 26 * (2 * gb) = 78 + 52 * gb := by
  ring

theorem weyl_quadratic_form_shift {v_norm_sq ν gb : ℝ} (hv : 0 ≤ v_norm_sq) (hgb : 0 ≤ gb) :
    ν * v_norm_sq ≤ (ν + 2 * gb) * v_norm_sq := by
  nlinarith

/-- 13–16. Loaded-Q Fano/Lorentzian scaling and L₁₈₄ hub-bridge diagonal dominance. -/
theorem loaded_Q_le_unloaded_Q {Q₀ Q_ext : ℝ} (h0 : 0 < Q₀) (hext : 0 < Q_ext) :
    (Q₀⁻¹ + Q_ext⁻¹)⁻¹ < Q₀ := by
  rw [inv_lt_comm₀ (by positivity) h0]
  exact lt_add_of_pos_right _ (inv_pos.mpr hext)

theorem fano_linewidth_inverse_Q {ω₀ Q_L : ℝ} (hω : 0 < ω₀) (hQ : 0 < Q_L) :
    0 < ω₀ / (2 * Q_L) := by
  positivity

theorem l184_hub_diag_pos {w gb : ℝ} (hw : 0 < w) (hgb : 0 ≤ gb) :
    0 < 78 * w + 26 * gb := by
  linarith

theorem l184_hub_diag_exceeds_bridge_diag {w gb : ℝ} (hw : 0 < w) (hgb : 0 ≤ gb) :
    2 * gb < 78 * w + 26 * gb := by
  linarith

/-- 17–20. 52:15 Möbius toroidal flux cancellation & anti-phase nulling identities. -/
theorem mobius_52_15_winding_product : 52 * 15 = 780 := by
  norm_num

theorem mobius_52_15_coprime : Nat.Coprime 52 15 := by
  norm_num

theorem mobius_antiphase_cos_null (θ : ℝ) :
    Real.cos θ + Real.cos (θ + Real.pi) = 0 := by
  rw [Real.cos_add_pi]
  ring

theorem mobius_cmrr_gain_ratio {A_dm A_cm : ℝ} (_hdm : 0 < A_dm) (hcm : 0 < A_cm)
    (h : A_cm < A_dm) : 1 < A_dm / A_cm := by
  exact (one_lt_div hcm).mpr h

#print axioms pt_unbroken_discriminant_pos
#print axioms pt_ep1_coalescence_zero
#print axioms pt_broken_discriminant_neg
#print axioms pt_splitting_sq_identity
#print axioms c26_ep1_mid_to_hem_ratio_gt_6
#print axioms c26_ep1_polar_to_hem_ratio_gt_2_9
#print axioms opa211_gbw_headroom_over_4_24mhz
#print axioms ad8065_gbw_headroom_over_4_24mhz
#print axioms weyl_bridge_shift_strict
#print axioms weyl_bridge_gap_invariant
#print axioms weyl_bridge_c26_trace
#print axioms weyl_quadratic_form_shift
#print axioms loaded_Q_le_unloaded_Q
#print axioms fano_linewidth_inverse_Q
#print axioms l184_hub_diag_pos
#print axioms l184_hub_diag_exceeds_bridge_diag
#print axioms mobius_52_15_winding_product
#print axioms mobius_52_15_coprime
#print axioms mobius_antiphase_cos_null
#print axioms mobius_cmrr_gain_ratio

end UHFT.TrackI
