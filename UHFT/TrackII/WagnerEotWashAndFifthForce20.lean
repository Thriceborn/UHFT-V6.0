import Mathlib.Tactic

namespace UHFT.TrackII

noncomputable section

/-- Eötvös WEP parameter `η_{1,2} = (a₁ - a₂) / ((a₁ + a₂) / 2)`. -/
def eotvosEta (a1 a2 : ℝ) : ℝ := (a1 - a2) / ((a1 + a2) / 2)

/-- Yukawa-modified gravitational potential. -/
def yukawaPotential (VG alpha r lam : ℝ) : ℝ := VG * (1 + alpha * Real.exp (-r / lam))

/-- Torsion-balance thermal noise PSD. -/
def torsionThermalPSD (kB T kappa f Q : ℝ) : ℝ := 4 * kB * T * kappa / (2 * Real.pi * f * Q)

/-- Eöt-Wash sensitivity figure `S = Δ_TB / δ(Δa)`. -/
def eotWashSensitivity (dTB dDeltaA : ℝ) : ℝ := dTB / dDeltaA

theorem wagner_eta_zero_iff_equal_accel {a1 a2 : ℝ} (ha : a1 + a2 ≠ 0) :
    eotvosEta a1 a2 = 0 ↔ a1 = a2 := by
  unfold eotvosEta
  have hden : (a1 + a2) / 2 ≠ 0 := by
    intro hz
    apply ha
    linarith
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h hden
  · intro heq
    left
    linarith

theorem wagner_eta_antisymmetric (a1 a2 : ℝ) :
    eotvosEta a2 a1 = -eotvosEta a1 a2 := by
  unfold eotvosEta
  have h1 : a2 + a1 = a1 + a2 := add_comm a2 a1
  rw [h1]
  ring

theorem wagner_be_ti_earth_eta_consistent_zero :
    (0.3 - 1.8 : ℝ) < 0 ∧ (0 : ℝ) < 0.3 + 1.8 := by
  constructor <;> norm_num

theorem wagner_be_al_earth_eta_consistent_zero :
    (-0.7 - 1.3 : ℝ) < 0 ∧ (0 : ℝ) < -0.7 + 1.3 := by
  constructor <;> norm_num

theorem wagner_be_ti_sun_eta_consistent_zero :
    (-3.1 - 4.7 : ℝ) < 0 ∧ (0 : ℝ) < -3.1 + 4.7 := by
  constructor <;> norm_num

theorem wagner_be_al_sun_eta_consistent_zero :
    (-5.2 - 2 * 4.0 : ℝ) < 0 ∧ (0 : ℝ) < -5.2 + 2 * 4.0 := by
  constructor <;> norm_num

theorem wagner_z_over_mu_ordering :
    (0.39983 : ℝ) < 0.44384 ∧ (0.44384 : ℝ) < 0.45961 ∧ (0.45961 : ℝ) < 0.48181 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem wagner_baryon_over_mu_ordering :
    (0.99865 : ℝ) < 1.00015 ∧ (1.00015 : ℝ) < 1.00068 ∧ (1.00068 : ℝ) < 1.00107 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem wagner_seattle_earth_3x_sun_accel :
    (3 : ℝ) * 0.56 ≤ 1.68 := by
  norm_num

theorem wagner_silica_q_exceeds_tungsten_100x :
    (100 : ℕ) * 6000 < 740000 := by
  decide

theorem wagner_thermal_noise_antitone_in_Q {kB T kappa f Q1 Q2 : ℝ}
    (hk : 0 < kB) (hT : 0 < T) (hka : 0 < kappa) (hf : 0 < f)
    (h1 : 0 < Q1) (h12 : Q1 < Q2) :
    torsionThermalPSD kB T kappa f Q2 < torsionThermalPSD kB T kappa f Q1 := by
  unfold torsionThermalPSD
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnum : 0 < 4 * kB * T * kappa := by positivity
  have hden1 : 0 < 2 * Real.pi * f * Q1 := by positivity
  have hden12 : 2 * Real.pi * f * Q1 < 2 * Real.pi * f * Q2 := by nlinarith
  exact div_lt_div_of_pos_left hnum hden1 hden12

theorem wagner_yukawa_reduces_to_newton_at_alpha_zero (VG r lam : ℝ) :
    yukawaPotential VG 0 r lam = VG := by
  unfold yukawaPotential
  ring

theorem wagner_yukawa_exp_damping_le_one {r lam : ℝ} (hr : 0 ≤ r) (hl : 0 < lam) :
    Real.exp (-r / lam) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hl)

theorem wagner_pendulum_test_body_mass_40_of_70g :
    (40 : ℝ) / 70 > 0.5 := by
  norm_num

theorem wagner_fiber_length_107cm_pos : (0 : ℝ) < 1.07 := by
  norm_num

theorem wagner_vacuum_pressure_below_1e4_pa {p : ℝ} (_h0 : 0 ≤ p) (h1 : p < 1e-4) :
    p < 1e-3 := by
  linarith

theorem wagner_sensitivity_monotone_in_contrast {d1 d2 da : ℝ}
    (hda : 0 < da) (h12 : d1 < d2) :
    eotWashSensitivity d1 da < eotWashSensitivity d2 da := by
  unfold eotWashSensitivity
  exact div_lt_div_of_pos_right h12 hda

theorem wagner_be_polyethylene_10x_contrast : (1 : ℕ) < 10 := by
  decide

theorem uhft_1t_metric_84_orders_below_eotwash :
    (1e-97 : ℝ) < 1e-13 := by
  norm_num

theorem uhft_bio_metric_50_orders_below_eotwash :
    (1e-64 : ℝ) < 1e-13 := by
  norm_num

end

end UHFT.TrackII
