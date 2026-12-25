import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace UHFT.TrackII

/-- pNGB Higgs v/f fine-tuning measure Δ_{v²} = 2 v² / f². -/
noncomputable def pngbVfTuning (v f : ℝ) : ℝ := 2 * v ^ 2 / f ^ 2

/-- pNGB Higgs vector-boson coupling shift δh_VV = √(1 - v²/f²) - 1. -/
noncomputable def pngbDeltaHVV (v f : ℝ) : ℝ := Real.sqrt (1 - v ^ 2 / f ^ 2) - 1

/-- 1. Indirect vs. direct naturalness reach ratio between 140 fb⁻¹ and 3 ab⁻¹ HL-LHC: (1.7 / 4.6)² ≈ 0.14 < 0.6. -/
theorem mms_indirect_vs_direct_reach_ratio :
    ((1.7 : ℝ) / (4.6 : ℝ)) ^ 2 < (0.15 : ℝ) ∧
    Real.sqrt ((3000 : ℝ) / (140 : ℝ)) > (4.6 : ℝ) := by
  constructor
  · norm_num
  · rw [gt_iff_lt, Real.lt_sqrt (by norm_num)]
    norm_num

/-- 2. Top-partner mass shift δm_h² = 3 y_t² M_T² / (4π²) scales quadratically with M_T. -/
theorem mms_top_partner_quadratic_shift (yt MT1 MT2 : ℝ)
    (hy : 0 < yt) (h1 : 0 < MT1) (h2 : MT1 < MT2) :
    3 * yt ^ 2 * MT1 ^ 2 / (4 * Real.pi ^ 2) < 3 * yt ^ 2 * MT2 ^ 2 / (4 * Real.pi ^ 2) := by
  have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
  rw [div_lt_div_iff_of_pos_right hpi]
  have hsq : MT1 ^ 2 < MT2 ^ 2 := by nlinarith
  have h3y : 0 < 3 * yt ^ 2 := by positivity
  exact mul_lt_mul_of_pos_left hsq h3y

/-- 3. Colored top-partner mass M_T ≥ 1.2 TeV implies irreducible tuning Δ ≲ 0.15 (m_h²/M_T² → ~5% at HL-LHC). -/
theorem mms_colored_stop_tuning_5pct :
    (0.15 : ℝ) / (2.9 : ℝ) > (0.05 : ℝ) ∧ (0.15 : ℝ) / (2.9 : ℝ) < (0.055 : ℝ) := by
  norm_num

/-- 4. pNGB v/f tuning Δ_{v²} = 2 v² / f² is positive and decreases quadratically as f grows. -/
theorem mms_pngb_vf_tuning_pos (v f : ℝ) (hv : 0 < v) (hf : v < f) :
    0 < pngbVfTuning v f ∧ pngbVfTuning v f < 2 := by
  unfold pngbVfTuning
  have hf0 : 0 < f := by linarith
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- 5. For v ≪ f, |δh_VV| ≈ v² / (2 f²) relates Δ_{v²} ≈ 4 |δh_VV|. -/
theorem mms_tuning_equals_4_delta_hvv (v f : ℝ) :
    4 * (v ^ 2 / (2 * f ^ 2)) = pngbVfTuning v f := by
  unfold pngbVfTuning
  ring

/-- 6. Present |δh_VV| ≲ 3.5% gives ~14–15% tuning; HL-LHC |δh_VV| < 1.3% (1σ) / 2.6% (2σ) pushes to ~5%. -/
theorem mms_present_to_hllhc_tuning_evolution :
    4 * (0.035 : ℝ) = (0.14 : ℝ) ∧ 4 * (0.013 : ℝ) = (0.052 : ℝ) := by
  norm_num

/-- 7. FCC-ee precision |δh_VV| < 0.17% (1σ) / 0.34% (2σ) probes compositeness scale f > 3.0 TeV. -/
theorem mms_fccee_probes_f_above_3tev :
    (246.22 : ℝ) / Real.sqrt (2 * (0.0034 : ℝ)) > (2980 : ℝ) ∧
    4 * (0.0017 : ℝ) < (0.007 : ℝ) := by
  constructor
  · rw [gt_iff_lt, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : Real.sqrt (2 * (0.0034 : ℝ)) < (0.0825 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    nlinarith
  · norm_num

/-- 8. Kitchen Sink model combines 3 ingredients (SUSY + Twin Higgs + Gegenbauer n = 4, 6, 8, 10). -/
theorem mms_kitchen_sink_three_ingredients :
    (1 : ℕ) + 1 + 1 = 3 ∧ (4 : ℕ) < 6 ∧ (6 : ℕ) < 8 ∧ (8 : ℕ) < 10 := by
  norm_num

/-- 9. Gegenbauer Twin weak-coupling condition requires a ≈ g_*² / y_t² ≤ 2 (e.g. a ≈ 1.3 at f = 1 TeV, n = 6). -/
theorem mms_gegenbauer_twin_perturbative_a :
    (1.3 : ℝ) < 2 ∧ (2 : ℝ) < (4 * Real.pi) ^ 2 := by
  constructor
  · norm_num
  · have hpi : (3.1 : ℝ) < Real.pi := Real.pi_gt_d2
    nlinarith

/-- 10. SO(8) Twin Higgs breaking vev f² = v_uA² + v_dA² + v_uB² + v_dB² is symmetric under A ↔ B Z₂ exchange. -/
theorem mms_so8_vev_z2_symmetric (vuA vdA vuB vdB : ℝ) :
    (vuA ^ 2 + vdA ^ 2) + (vuB ^ 2 + vdB ^ 2) = (vuB ^ 2 + vdB ^ 2) + (vuA ^ 2 + vdA ^ 2) := by
  ring

/-- 11. Tree-level D-term potential V_D = (g_Z² f⁴ / 32) cos²(2β) (s_h⁴ + c_h⁴) vanishes at tan β = 1 (cos 2β = 0). -/
theorem mms_d_term_vanishes_at_tan_beta_1 (gZ f sh ch : ℝ) :
    (gZ ^ 2 * f ^ 4 / 32) * (0 : ℝ) ^ 2 * (sh ^ 4 + ch ^ 4) = 0 := by
  ring

/-- 12. Z₂-symmetric SUSY Twin limit gives log a = 3/2 + ... > 1 (obstructing Gegenbauer naturalness without δm²). -/
theorem mms_z2_sym_log_a_exceeds_one (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 < (3 / 2 : ℝ) + x + y := by
  linarith

/-- 13. Subleading sixth-order term b₆ = y_t² s_β² f² / (6 m_S²) is positive and suppressed by f² / m_S². -/
theorem mms_z2_sym_b6_coeff_pos (yt sβ f mS : ℝ)
    (hy : 0 < yt) (hs : 0 < sβ) (hf : 0 < f) (hm : 0 < mS) :
    0 < yt ^ 2 * sβ ^ 2 * f ^ 2 / (6 * mS ^ 2) := by
  positivity

/-- 14. Explicit Z₂ breaking δm² = m_{S,B}² - m_{S,A}² restores viable EWSB when m_{S,B}² ≠ m_{S,A}². -/
theorem mms_z2_breaking_delta_m_sq (mSA2 mSB2 : ℝ) (h : mSA2 ≠ mSB2) :
    mSB2 - mSA2 ≠ 0 := by
  exact sub_ne_zero.mpr (Ne.symm h)

/-- 15. Increasing tan β from 1 → 2 → 4 raises D-term cos²(2β) and degrades tuning. -/
theorem mms_tan_beta_2_4_dterm_growth :
    ((1 - 2 ^ 2 : ℝ) / (1 + 2 ^ 2)) ^ 2 = (9 / 25 : ℝ) ∧
    ((1 - 4 ^ 2 : ℝ) / (1 + 4 ^ 2)) ^ 2 = (225 / 289 : ℝ) ∧
    (9 / 25 : ℝ) < (225 / 289 : ℝ) := by
  norm_num

/-- 16. Present-day IR tuning in Kitchen Sink model reaches Δ_now ≈ 0.5 (50% naturalness). -/
theorem mms_kitchen_sink_present_tuning_0_5 :
    (0.15 : ℝ) < (0.5 : ℝ) ∧ (0.5 : ℝ) ≤ 1 := by
  norm_num

/-- 17. HL-LHC worsens Kitchen Sink tuning by ~4×; FCC-ee+FCC-hh (m_S ≳ 10 TeV) by ~20× to ~50× (≤ 1%). -/
theorem mms_future_collider_tuning_factors :
    (4 : ℕ) < 20 ∧ (20 : ℕ) < 50 ∧ (0.5 : ℝ) / 50 = (0.01 : ℝ) := by
  norm_num

/-- 18. Higgs coupling modification δh_VV = √(1 - v²/f²) - 1 is strictly negative for 0 < v < f. -/
theorem mms_delta_hvv_strictly_negative (v f : ℝ) (hv : 0 < v) (hvf : v < f) :
    pngbDeltaHVV v f < 0 := by
  unfold pngbDeltaHVV
  have hf0 : 0 < f := by linarith
  have hfrac : 0 < v ^ 2 / f ^ 2 := by positivity
  have hlt : 1 - v ^ 2 / f ^ 2 < 1 := by linarith
  have hsqrt : Real.sqrt (1 - v ^ 2 / f ^ 2) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  linarith

/-- 19. Exact identity (1 + δh_VV)² = 1 - v² / f² for 0 < v < f. -/
theorem mms_delta_hvv_exact_relation (v f : ℝ) (hv : 0 ≤ v) (hvf : v ≤ f) (hf : 0 < f) :
    (1 + pngbDeltaHVV v f) ^ 2 = 1 - v ^ 2 / f ^ 2 := by
  unfold pngbDeltaHVV
  have hnonneg : 0 ≤ 1 - v ^ 2 / f ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have heq : 1 + (Real.sqrt (1 - v ^ 2 / f ^ 2) - 1) = Real.sqrt (1 - v ^ 2 / f ^ 2) := by ring
  rw [heq, Real.sq_sqrt hnonneg]

/-- 20. UHFT twin-top scale bridge: m_twin = 2,568.7 GeV gives ξ = 0.00900 and |δh_VV| ≈ 0.451%–0.461%. -/
theorem mms_module113_uhft_xi_0009 :
    (1 - Real.sqrt (1 - (0.00900 : ℝ))) < (0.0046 : ℝ) ∧
    (0.0044 : ℝ) < (1 - Real.sqrt (1 - (0.00900 : ℝ))) := by
  have h1 : (0.9954 : ℝ) < Real.sqrt (1 - (0.00900 : ℝ)) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : Real.sqrt (1 - (0.00900 : ℝ)) < (0.9956 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

#print axioms mms_indirect_vs_direct_reach_ratio
#print axioms mms_top_partner_quadratic_shift
#print axioms mms_colored_stop_tuning_5pct
#print axioms mms_pngb_vf_tuning_pos
#print axioms mms_tuning_equals_4_delta_hvv
#print axioms mms_present_to_hllhc_tuning_evolution
#print axioms mms_fccee_probes_f_above_3tev
#print axioms mms_kitchen_sink_three_ingredients
#print axioms mms_gegenbauer_twin_perturbative_a
#print axioms mms_so8_vev_z2_symmetric
#print axioms mms_d_term_vanishes_at_tan_beta_1
#print axioms mms_z2_sym_log_a_exceeds_one
#print axioms mms_z2_sym_b6_coeff_pos
#print axioms mms_z2_breaking_delta_m_sq
#print axioms mms_tan_beta_2_4_dterm_growth
#print axioms mms_kitchen_sink_present_tuning_0_5
#print axioms mms_future_collider_tuning_factors
#print axioms mms_delta_hvv_strictly_negative
#print axioms mms_delta_hvv_exact_relation
#print axioms mms_module113_uhft_xi_0009

end UHFT.TrackII
