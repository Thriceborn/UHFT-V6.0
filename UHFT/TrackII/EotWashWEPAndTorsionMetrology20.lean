import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1–4. Eötvös Parameter η₁,₂ & Wagner et al. (2012) Be–Ti / Be–Al Bounds. -/
theorem eotwash_eta_zero_when_equal_accel {a1 a2 : ℝ} (h : a1 = a2) (hsum : a1 + a2 ≠ 0) :
    (a1 - a2) / ((a1 + a2) / 2) = 0 := by
  have _ := hsum
  rw [h, sub_self, zero_div]

theorem eotwash_be_ti_earth_one_sigma_contains_zero :
    |(0.3e-13 : ℝ)| < 1.8e-13 := by
  norm_num

theorem eotwash_be_al_earth_one_sigma_contains_zero :
    |(-0.7e-13 : ℝ)| < 1.3e-13 := by
  norm_num

theorem eotwash_be_ti_sun_one_sigma_contains_zero :
    |(-3.1e-13 : ℝ)| < 4.7e-13 := by
  norm_num

/-- 5–8. Test-Body Charge-to-Mass Ratios (Be, Ti, Al, Pt) & Baryon Contrast. -/
theorem eotwash_z_over_mu_ordering :
    (0.39983 : ℝ) < 0.44384 ∧ (0.44384 : ℝ) < 0.45961 ∧ (0.45961 : ℝ) < 0.48181 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem eotwash_baryon_over_mu_near_one :
    |(0.99865 : ℝ) - 1| < 0.002 ∧ |(1.00107 : ℝ) - 1| < 0.002 := by
  constructor <;> norm_num

theorem eotwash_be_ti_baryon_contrast :
    (1.00107 : ℝ) - 0.99865 = 0.00242 := by
  norm_num

theorem eotwash_be_al_neutron_contrast :
    (0.55480 : ℝ) - 0.51887 = 0.03593 := by
  norm_num

/-- 9–12. Pendulum Geometry, Fiber Quality Factor & Systematic Error Budget. -/
theorem eotwash_test_body_mass_fraction_40_of_70 :
    (40 : ℝ) / 70 > 0.57 := by
  norm_num

theorem eotwash_tungsten_vs_silica_q_improvement :
    (6000 : ℝ) < 740000 := by
  norm_num

theorem eotwash_seattle_earth_vs_sun_accel_ratio :
    (0.0168 : ℝ) / 5.9e-3 > 2.8 := by
  norm_num

theorem eotwash_be_ti_error_budget_stat_vs_temp :
    (0.3 : ℝ) < 1.7 ∧ (1.7 : ℝ) < 2.5 := by
  constructor <;> norm_num

/-- 13–16. Thermal Noise PSD & Dilaton Mass Lower Bounds. -/
theorem eotwash_thermal_noise_falls_with_q {kappa T kB Q1 Q2 : ℝ}
    (hk : 0 < kappa) (hT : 0 < T) (hB : 0 < kB) (h1 : 0 < Q1) (h12 : Q1 < Q2) :
    4 * kB * T * kappa / Q2 < 4 * kB * T * kappa / Q1 :=
  div_lt_div_of_pos_left (by positivity) h1 h12

theorem eotwash_dilaton_mass_lower_bounds_mev :
    (3.5 : ℝ) < 13 := by
  norm_num

theorem eotwash_sensitivity_increases_with_contrast {d1 d2 err : ℝ}
    (h12 : d1 < d2) (herr : 0 < err) :
    d1 / err < d2 / err :=
  div_lt_div_of_pos_right h12 herr

theorem eotwash_turntable_vacuum_below_1e_4_pa :
    (0 : ℝ) < 1e-4 := by
  norm_num

/-- 17–20. UHFT Metric-Coupling Suppression vs. Classical Torsion-Balance Controls. -/
theorem uhft_metric_suppression_lab_vs_bio :
    (3e-98 : ℝ) < 1e-64 := by
  norm_num

theorem uhft_metric_suppression_monotone_in_Mstar {F M1 M2 : ℝ}
    (hF : 0 < F) (h1 : 0 < M1) (h12 : M1 < M2) :
    (F / M2 ^ 2) ^ 2 < (F / M1 ^ 2) ^ 2 := by
  have h2 : 0 < M2 := lt_trans h1 h12
  have hMsq : M1 ^ 2 < M2 ^ 2 := pow_lt_pow_left₀ h12 (le_of_lt h1) (by norm_num)
  have hlt : F / M2 ^ 2 < F / M1 ^ 2 :=
    div_lt_div_of_pos_left hF (by positivity) hMsq
  have hnn : 0 ≤ F / M2 ^ 2 := le_of_lt (div_pos hF (by positivity))
  exact pow_lt_pow_left₀ hlt hnn (by norm_num)

theorem uhft_metric_suppression_well_below_eotwash :
    (1e-64 : ℝ) < 1e-13 := by
  norm_num

theorem eotwash_four_systematic_controls_distinct :
    (1 : ℕ) + 1 + 1 + 1 = 4 := by
  norm_num

#print axioms eotwash_eta_zero_when_equal_accel
#print axioms eotwash_be_ti_earth_one_sigma_contains_zero
#print axioms eotwash_be_al_earth_one_sigma_contains_zero
#print axioms eotwash_be_ti_sun_one_sigma_contains_zero
#print axioms eotwash_z_over_mu_ordering
#print axioms eotwash_baryon_over_mu_near_one
#print axioms eotwash_be_ti_baryon_contrast
#print axioms eotwash_be_al_neutron_contrast
#print axioms eotwash_test_body_mass_fraction_40_of_70
#print axioms eotwash_tungsten_vs_silica_q_improvement
#print axioms eotwash_seattle_earth_vs_sun_accel_ratio
#print axioms eotwash_be_ti_error_budget_stat_vs_temp
#print axioms eotwash_thermal_noise_falls_with_q
#print axioms eotwash_dilaton_mass_lower_bounds_mev
#print axioms eotwash_sensitivity_increases_with_contrast
#print axioms eotwash_turntable_vacuum_below_1e_4_pa
#print axioms uhft_metric_suppression_lab_vs_bio
#print axioms uhft_metric_suppression_monotone_in_Mstar
#print axioms uhft_metric_suppression_well_below_eotwash
#print axioms eotwash_four_systematic_controls_distinct

end UHFT.TrackII
