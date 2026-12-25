import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace UHFT.TrackII

noncomputable section

/-- Zero-ripple `ℤ₃` tri-phase surface excitation `∑ Ψ_k²`. -/
def z3TriPhaseEnergy (A theta : ℝ) : ℝ :=
  (A * Real.cos theta) ^ 2 + (A * Real.cos (theta - 2 * Real.pi / 3)) ^ 2 +
  (A * Real.cos (theta + 2 * Real.pi / 3)) ^ 2

/-- Corke–Enloe–Wilkinson SDBD `V^(7/2)` dissipated power scaling. -/
def sdbdPowerLaw (V V0 P0 : ℝ) : ℝ := P0 * (V / V0) ^ (7 / 2 : ℝ)

/-- `φ`-Kepler pyramid height `h = a₀ √φ`. -/
def keplerAltitude (a0 : ℝ) : ℝ := a0 * Real.sqrt ((1 + Real.sqrt 5) / 2)

/-- `φ`-Kepler slant apothem `s = a₀ φ`. -/
def keplerSlant (a0 : ℝ) : ℝ := a0 * ((1 + Real.sqrt 5) / 2)

/-- Quadratic horn cross-sectional area `S(z) = A₀ (1 - z / h)²`. -/
def websterArea (A0 z h : ℝ) : ℝ := A0 * (1 - z / h) ^ 2

private lemma cos_two_pi_div_three_val : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

private lemma sin_two_pi_div_three_val : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- 1. `ℤ₃` tri-phase excitation energy is phase-invariant (`(3/2) A²`, zero ripple). -/
theorem z3_triphase_zero_ripple_constant (A theta : ℝ) :
    z3TriPhaseEnergy A theta = (3 / 2 : ℝ) * A ^ 2 := by
  unfold z3TriPhaseEnergy
  rw [Real.cos_sub, Real.cos_add, cos_two_pi_div_three_val, sin_two_pi_div_three_val]
  have h : (A * Real.cos theta) ^ 2 +
      (A * (Real.cos theta * (-1 / 2) + Real.sin theta * (Real.sqrt 3 / 2))) ^ 2 +
      (A * (Real.cos theta * (-1 / 2) - Real.sin theta * (Real.sqrt 3 / 2))) ^ 2 =
      (3 / 2 : ℝ) * A ^ 2 * (Real.sin theta ^ 2 + Real.cos theta ^ 2) := by
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring
  rw [h, Real.sin_sq_add_cos_sq, mul_one]

/-- 2. `ℤ₃` tri-phase instantaneous amplitudes sum identically to zero. -/
theorem z3_triphase_sum_zero (theta : ℝ) :
    Real.cos theta + Real.cos (theta - 2 * Real.pi / 3) +
    Real.cos (theta + 2 * Real.pi / 3) = 0 := by
  rw [Real.cos_sub, Real.cos_add, cos_two_pi_div_three_val]
  ring

/-- 3. `ℤ₃` tri-phase energy is strictly positive for nonzero drive amplitude `A ≠ 0`. -/
theorem z3_triphase_strictly_pos {A : ℝ} (hA : A ≠ 0) (theta : ℝ) :
    0 < z3TriPhaseEnergy A theta := by
  rw [z3_triphase_zero_ripple_constant]
  have hsq : 0 < A ^ 2 := sq_pos_of_ne_zero hA
  positivity

/-- 4. SDBD power scaling `V^(7/2)` increases strictly with drive voltage `V`. -/
theorem sdbd_power_monotone_in_voltage {V1 V2 V0 P0 : ℝ}
    (h0 : 0 < V0) (hP : 0 < P0) (h1 : 0 ≤ V1) (h12 : V1 < V2) :
    sdbdPowerLaw V1 V0 P0 < sdbdPowerLaw V2 V0 P0 := by
  unfold sdbdPowerLaw
  have hrpow : (V1 / V0) ^ (7 / 2 : ℝ) < (V2 / V0) ^ (7 / 2 : ℝ) :=
    Real.rpow_lt_rpow (div_nonneg h1 (le_of_lt h0)) (div_lt_div_of_pos_right h12 h0) (by norm_num)
  exact mul_lt_mul_of_pos_left hrpow hP

/-- 5. SDBD electro-fluid efficiency remains strictly below `1%` (`0.001 ≤ η ≤ 0.002`). -/
theorem sdbd_efficiency_ceiling_sub_one_pct {eta : ℝ} (h0 : 0.001 ≤ eta) (h1 : eta ≤ 0.002) :
    0 < eta ∧ eta < 0.01 := by
  constructor <;> linarith

/-- 6. Rogers RO3006 (`ε_r = 6.15`) refractive index `√6.15 ∈ (2.47, 2.49)`. -/
theorem ro3006_refractive_index_bracket :
    (2.47 : ℝ) < Real.sqrt 6.15 ∧ Real.sqrt 6.15 < (2.49 : ℝ) := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.47)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.49)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- 7. Rogers RO3006 dielectric loss tangent `0.0020 < 0.01`. -/
theorem ro3006_loss_tangent_low : (0.0020 : ℝ) < 0.01 := by
  norm_num

/-- 8. `φ`-Kepler Pythagorean identity: `s² - h² = a₀²` (since `φ² - φ = 1`). -/
theorem kepler_slant_sq_minus_height_sq {a0 : ℝ} :
    keplerSlant a0 ^ 2 - keplerAltitude a0 ^ 2 = a0 ^ 2 := by
  unfold keplerSlant keplerAltitude
  have hphi_pos : 0 ≤ (1 + Real.sqrt 5) / 2 := by linarith [Real.sqrt_nonneg 5]
  have hsqrt_phi : Real.sqrt ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 :=
    Real.sq_sqrt hphi_pos
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, mul_pow, hsqrt_phi]
  nlinarith

/-- 9. `φ`-Kepler height-to-base ratio `h / b ∈ (0.63, 0.64)`. -/
theorem kepler_height_to_base_ratio_bracket :
    (0.63 : ℝ) < keplerAltitude (1 / 2) ∧ keplerAltitude (1 / 2) < (0.64 : ℝ) := by
  unfold keplerAltitude
  have h5_lo : (2.2360 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2360)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have h5_hi : Real.sqrt 5 < (2.2361 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2361)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hphi_lo : (1.26 : ℝ) ^ 2 < (1 + Real.sqrt 5) / 2 := by linarith
  have hphi_hi : (1 + Real.sqrt 5) / 2 < (1.28 : ℝ) ^ 2 := by linarith
  have hsqrt_lo : (1.26 : ℝ) < Real.sqrt ((1 + Real.sqrt 5) / 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.26)]
    exact Real.sqrt_lt_sqrt (by positivity) hphi_lo
  have hsqrt_hi : Real.sqrt ((1 + Real.sqrt 5) / 2) < (1.28 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.28)]
    exact Real.sqrt_lt_sqrt (by positivity) hphi_hi
  constructor <;> linarith

/-- 10. `φ`-Kepler slant-to-base ratio `s / b ∈ (0.80, 0.81)`. -/
theorem kepler_slant_to_base_ratio_bracket :
    (0.80 : ℝ) < keplerSlant (1 / 2) ∧ keplerSlant (1 / 2) < (0.81 : ℝ) := by
  unfold keplerSlant
  have h5_lo : (2.2360 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2360)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have h5_hi : Real.sqrt 5 < (2.2361 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2361)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  constructor <;> linarith

/-- 11. `φ`-Kepler slope cosine equals `1 / φ`. -/
theorem kepler_slope_cos_eq_inv_phi :
    (1 / 2 : ℝ) / keplerSlant (1 / 2) = 1 / ((1 + Real.sqrt 5) / 2) := by
  unfold keplerSlant
  have hpos : (1 + Real.sqrt 5) / 2 ≠ 0 := by positivity
  field_simp [hpos]

/-- 12. Ultrasonic horn amplitude/area taper ratio `200 / 10 = 20`. -/
theorem ultrasonic_horn_taper_20_to_1 : (200 : ℝ) / 10 = 20 := by
  norm_num

/-- 13. RF concentrator indentation ratio `4.5 / 75 = 0.06`. -/
theorem rf_concentrator_indentation_ratio : (4.5 : ℝ) / 75 = 0.06 := by
  norm_num

/-- 14. Design indentation ratios (`0.05`, `0.06`) lie within `[0.008, 0.08]`. -/
theorem midpoint_indentation_within_design_band :
    (0.008 : ℝ) ≤ 0.05 ∧ (0.05 : ℝ) ≤ 0.08 ∧ (0.06 : ℝ) ≤ 0.08 := by
  norm_num

/-- 15. Webster horn square-root area `√S(z) = √A₀ (1 - z/h)` is linear in `z`. -/
theorem webster_sqrt_area_linear {A0 z h : ℝ} (hA : 0 < A0) (hh : 0 < h) (hz : z ≤ h) :
    Real.sqrt (websterArea A0 z h) = Real.sqrt A0 * (1 - z / h) := by
  unfold websterArea
  have h1z : 0 ≤ 1 - z / h := by
    rw [sub_nonneg, div_le_one hh]
    exact hz
  rw [Real.sqrt_mul (le_of_lt hA), Real.sqrt_sq h1z]

/-- 16. Webster horn cross-sectional area decreases strictly toward the apex (`z₁ < z₂ ≤ h`). -/
theorem webster_area_monotone_decreasing {A0 z1 z2 h : ℝ}
    (hA : 0 < A0) (hh : 0 < h) (hz1 : z1 < z2) (hz2 : z2 ≤ h) :
    websterArea A0 z2 h < websterArea A0 z1 h := by
  unfold websterArea
  have hlt : 1 - z2 / h < 1 - z1 / h := by
    have hd : z1 / h < z2 / h := div_lt_div_of_pos_right hz1 hh
    linarith
  have hnn : 0 ≤ 1 - z2 / h := by
    rw [sub_nonneg, div_le_one hh]
    exact hz2
  have hsq : (1 - z2 / h) ^ 2 < (1 - z1 / h) ^ 2 := by nlinarith
  exact mul_lt_mul_of_pos_left hsq hA

/-- 17. Slanted E24 `620 nH` inductor lies within `0.5%` of ideal `1000 / φ nH`. -/
theorem l9_slanted_e24_620nh_within_half_pct_ideal :
    |(620 : ℝ) - 1000 / ((1 + Real.sqrt 5) / 2)| / (1000 / ((1 + Real.sqrt 5) / 2)) < 0.005 := by
  have h5_lo : (2.2360 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2360)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have h5_hi : Real.sqrt 5 < (2.2361 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2361)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hphi_pos : 0 < (1 + Real.sqrt 5) / 2 := by linarith
  have hden_pos : 0 < 1000 / ((1 + Real.sqrt 5) / 2) := by positivity
  have hid_lo : (618.02 : ℝ) < 1000 / ((1 + Real.sqrt 5) / 2) := by
    rw [lt_div_iff₀ hphi_pos]
    linarith
  have hid_hi : 1000 / ((1 + Real.sqrt 5) / 2) < (618.05 : ℝ) := by
    rw [div_lt_iff₀ hphi_pos]
    linarith
  rw [div_lt_iff₀ hden_pos, abs_lt]
  constructor <;> linarith

/-- 18. `L₉` apex rejection gain exceeds `12 dB` (`60.23 - 47.425 > 12`). -/
theorem l9_rejection_gain_8db_factor : (60.23 : ℝ) - 47.425 > 12 := by
  norm_num

/-- 19. `C₂₆` `(N - 2)` angular dither step `360 / 78 < 4.62°`. -/
theorem c26_n_minus_2_dither_deg : (360 : ℝ) / 78 < 4.62 := by
  norm_num

/-- 20. Tri-phase (`3`) and `C₂₆` (`26`) are coprime (`gcd 3 26 = 1`). -/
theorem d3h_3phase_coprime_26 : Nat.Coprime 3 26 := by
  decide

end

end UHFT.TrackII
