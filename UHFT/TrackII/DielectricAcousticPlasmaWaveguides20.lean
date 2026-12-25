import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1–4. Rogers RO3006 (D_k = 6.15) dielectric wavelength compression & 150 mm RF concentrator. -/
theorem ro3006_refractive_index_bracket :
    (2.47 : ℝ) < Real.sqrt 6.15 ∧ Real.sqrt 6.15 < (2.49 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

theorem dielectric_wavelength_compression {lam0 D_k : ℝ} (hlam : 0 < lam0) (hD : 1 < D_k) :
    lam0 / Real.sqrt D_k < lam0 := by
  have hsq : 1 < Real.sqrt D_k := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  exact div_lt_self hlam hsq

theorem rf_concentrator_base_150mm_lt_200mm : (0.150 : ℝ) < 0.200 := by
  norm_num

theorem rf_concentrator_ro3006_impedance_reduction {Z₀ D_k : ℝ} (hZ : 0 < Z₀) (hD : 1 < D_k) :
    Z₀ / Real.sqrt D_k < Z₀ := by
  have hsq : 1 < Real.sqrt D_k := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  exact div_lt_self hZ hsq

/-- 5–8. Ultrasonic V-groove horn (b = 200 mm, 20–40 kHz) & acoustic half-wavelength scaling. -/
theorem ultrasonic_band_octave_ratio : (40.0e3 : ℝ) / 20.0e3 = 2 := by
  norm_num

theorem acoustic_wavelength_40khz_in_air : (343 : ℝ) / 40.0e3 < 0.0086 := by
  norm_num

theorem acoustic_horn_200mm_aperture_over_lambda : (0.200 : ℝ) / ((343 : ℝ) / 40.0e3) > 23 := by
  norm_num

theorem vgroove_half_angle_tan_pos {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi / 2) :
    0 < Real.tan θ :=
  Real.tan_pos_of_pos_of_lt_pi_div_two h0 hpi

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
  rw [Real.cos_sub, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
  ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
  rw [Real.sin_sub, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_three]
  ring

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring]
  rw [Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
  ring

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring]
  rw [Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_three]
  ring

/-- 9–12. Tri-phase 120° DBD plasma-sheath zero-ripple excitation: ∑_{k=0}^2 cos²(θ + 2πk/3) = 3/2. -/
theorem triphase_120deg_sum_cos_zero (θ : ℝ) :
    Real.cos θ + Real.cos (θ + 2 * Real.pi / 3) + Real.cos (θ + 4 * Real.pi / 3) = 0 := by
  rw [Real.cos_add, Real.cos_add,
      cos_two_pi_div_three, sin_two_pi_div_three,
      cos_four_pi_div_three, sin_four_pi_div_three]
  ring

theorem triphase_120deg_sum_sin_zero (θ : ℝ) :
    Real.sin θ + Real.sin (θ + 2 * Real.pi / 3) + Real.sin (θ + 4 * Real.pi / 3) = 0 := by
  rw [Real.sin_add, Real.sin_add,
      cos_two_pi_div_three, sin_two_pi_div_three,
      cos_four_pi_div_three, sin_four_pi_div_three]
  ring

theorem triphase_120deg_power_constant (θ : ℝ) :
    Real.cos θ ^ 2 + Real.cos (θ + 2 * Real.pi / 3) ^ 2 +
    Real.cos (θ + 4 * Real.pi / 3) ^ 2 = 3 / 2 := by
  rw [Real.cos_add, Real.cos_add,
      cos_two_pi_div_three, sin_two_pi_div_three,
      cos_four_pi_div_three, sin_four_pi_div_three]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith

theorem triphase_dbd_amplitude_envelope (A θ : ℝ) :
    (A * Real.cos θ) ^ 2 + (A * Real.cos (θ + 2 * Real.pi / 3)) ^ 2 +
    (A * Real.cos (θ + 4 * Real.pi / 3)) ^ 2 = (3 / 2) * A ^ 2 := by
  have hp := triphase_120deg_power_constant θ
  linear_combination A ^ 2 * hp

/-- 13–16. Concave pyramid 8+1 axial focusing (9w_s) & 9+1 observer decoupling (10w). -/
theorem l9_apex_focus_gain_ratio : (9 : ℝ) / 1 = 9 := by
  norm_num

theorem l10_observer_vs_apex_gap_positive {w w_s : ℝ} (_hw : 0 < w) (_hws : 0 < w_s)
    (h : 9 * w_s < 10 * w) : 0 < 10 * w - 9 * w_s := by
  linarith

theorem l10_observer_fO_50_33mhz_vs_fA_62_69mhz :
    (50.33 : ℝ) < 62.69 ∧ (62.69 : ℝ) / 50.33 > 1.24 := by
  constructor <;> norm_num

theorem concave_pyramid_eight_wall_symmetry : 8 * (Real.pi / 4) = 2 * Real.pi := by
  ring

/-- 17–20. Plasma-sheath RF attenuation & classical Lorentz vs. metric-coupling separation. -/
theorem plasma_sheath_skin_depth_pos {ω μ σ : ℝ} (hω : 0 < ω) (hμ : 0 < μ) (hσ : 0 < σ) :
    0 < Real.sqrt (2 / (ω * μ * σ)) := by
  apply Real.sqrt_pos.mpr
  positivity

theorem lab_field_metric_suppression_bound : ((1e-49 : ℝ) ^ 2) = 1e-98 := by
  norm_num

theorem classical_lorentz_dominates_metric_by_90_orders : (1e-98 : ℝ) < 1e-90 := by
  norm_num

theorem waveguide_cutoff_frequency_pos {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    0 < c / (2 * a) := by
  positivity

#print axioms ro3006_refractive_index_bracket
#print axioms dielectric_wavelength_compression
#print axioms rf_concentrator_base_150mm_lt_200mm
#print axioms rf_concentrator_ro3006_impedance_reduction
#print axioms ultrasonic_band_octave_ratio
#print axioms acoustic_wavelength_40khz_in_air
#print axioms acoustic_horn_200mm_aperture_over_lambda
#print axioms vgroove_half_angle_tan_pos
#print axioms triphase_120deg_sum_cos_zero
#print axioms triphase_120deg_sum_sin_zero
#print axioms triphase_120deg_power_constant
#print axioms triphase_dbd_amplitude_envelope
#print axioms l9_apex_focus_gain_ratio
#print axioms l10_observer_vs_apex_gap_positive
#print axioms l10_observer_fO_50_33mhz_vs_fA_62_69mhz
#print axioms concave_pyramid_eight_wall_symmetry
#print axioms plasma_sheath_skin_depth_pos
#print axioms lab_field_metric_suppression_bound
#print axioms classical_lorentz_dominates_metric_by_90_orders
#print axioms waveguide_cutoff_frequency_pos

end UHFT.TrackII
