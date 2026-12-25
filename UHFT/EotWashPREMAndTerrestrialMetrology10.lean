import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace UHFT.EotWashPREMAndTerrestrialMetrology10

-- 1. Eot-Wash WEP bound |eta| < 2e-13 implies symmetric window
theorem eotwash_wep_eta_symmetric_window (eta : ℝ) (h_wep : |eta| < 2e-13) :
    (-2e-13 : ℝ) < eta ∧ eta < 2e-13 := by
  exact abs_lt.mp h_wep

-- 2. Yukawa potential |alpha| * exp(-r / lam) / r is positive and antitone in r > 0
theorem yukawa_potential_pos_and_antitone (alpha lam r1 r2 : ℝ)
    (ha : 0 < alpha) (hlam : 0 < lam) (hr1 : 0 < r1) (h12 : r1 ≤ r2) :
    0 < alpha * Real.exp (-r2 / lam) / r2 ∧
    alpha * Real.exp (-r2 / lam) / r2 ≤ alpha * Real.exp (-r1 / lam) / r1 := by
  have hr2 : 0 < r2 := by linarith
  constructor
  · exact div_pos (mul_pos ha (Real.exp_pos _)) hr2
  · have h_exp : Real.exp (-r2 / lam) ≤ Real.exp (-r1 / lam) := by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (by linarith) hlam.le
    have h_num : alpha * Real.exp (-r2 / lam) ≤ alpha * Real.exp (-r1 / lam) :=
      mul_le_mul_of_nonneg_left h_exp ha.le
    exact div_le_div₀ (mul_nonneg ha.le (Real.exp_pos _).le) h_num hr1 h12

-- 3. PREM whole-Earth normal-mode azimuthal degeneracy 2*l + 1 is positive and odd
theorem prem_normal_mode_degeneracy_pos_odd (l : ℕ) :
    0 < 2 * l + 1 ∧ (2 * l + 1) % 2 = 1 := by
  constructor <;> omega

-- 4. IGRF-14 / WMM2025 South Atlantic Anomaly minimum 22,094 nT < 26,000 nT
theorem igrf14_saa_minimum_below_contour :
    (22094 : ℝ) < 26000 := by
  norm_num

-- 5. Schumann ideal spherical cavity mode f_n = f0 * sqrt(n * (n + 1)) is strictly increasing
theorem schumann_ideal_mode_strict_mono (f0 : ℝ) (n1 n2 : ℕ)
    (hf0 : 0 < f0) (h12 : n1 < n2) :
    f0 * Real.sqrt ((n1 : ℝ) * ((n1 : ℝ) + 1)) < f0 * Real.sqrt ((n2 : ℝ) * ((n2 : ℝ) + 1)) := by
  apply mul_lt_mul_of_pos_left _ hf0
  apply Real.sqrt_lt_sqrt (by positivity)
  have h_cast : (n1 : ℝ) < (n2 : ℝ) := Nat.cast_lt.mpr h12
  nlinarith

-- 6. Schumann empirical modes spacing & strict separation below 40 Hz
theorem schumann_empirical_spacing_below_40hz :
    (14.3 : ℝ) - 7.83 = 6.47 ∧ (33.8 : ℝ) < 40.0 := by
  constructor <;> norm_num

-- 7. Beyond EPICA Mid-Pleistocene Transition period jump: 100 kyr / 41 kyr > 2
theorem beyond_epica_mpt_period_ratio_gt_two :
    (2 : ℝ) < 100 / 41 := by
  norm_num

-- 8. Metric jitter strain floor Delta_h = ell_star / L is antitone in L
theorem interferometer_strain_floor_antitone (ell_star L1 L2 : ℝ)
    (hell : 0 < ell_star) (hL1 : 0 < L1) (h12 : L1 ≤ L2) :
    ell_star / L2 ≤ ell_star / L1 := by
  exact div_le_div_of_nonneg_left hell.le hL1 h12

-- 9. Torsion-balance quadrature noise floor
theorem torsion_balance_quadrature_noise_floor (s_th s_seis s_mag : ℝ) :
    s_th ^ 2 ≤ s_th ^ 2 + s_seis ^ 2 + s_mag ^ 2 := by
  nlinarith [sq_nonneg s_seis, sq_nonneg s_mag]

-- 10. Canonical Module 68 closure
theorem eotwash_prem_metrology_canonical_closure
    (eta alpha lam r1 r2 ell_star L1 L2 : ℝ)
    (h_wep : |eta| < 2e-13) (ha : 0 < alpha) (hlam : 0 < lam)
    (hr1 : 0 < r1) (h12 : r1 ≤ r2) (hell : 0 < ell_star) (hL1 : 0 < L1) (hL12 : L1 ≤ L2) :
    ((-2e-13 : ℝ) < eta ∧ eta < 2e-13) ∧
    alpha * Real.exp (-r2 / lam) / r2 ≤ alpha * Real.exp (-r1 / lam) / r1 ∧
    (22094 : ℝ) < 26000 ∧
    (2 : ℝ) < 100 / 41 ∧
    ell_star / L2 ≤ ell_star / L1 := by
  exact ⟨eotwash_wep_eta_symmetric_window eta h_wep,
         (yukawa_potential_pos_and_antitone alpha lam r1 r2 ha hlam hr1 h12).2,
         igrf14_saa_minimum_below_contour,
         beyond_epica_mpt_period_ratio_gt_two,
         interferometer_strain_floor_antitone ell_star L1 L2 hell hL1 hL12⟩

end UHFT.EotWashPREMAndTerrestrialMetrology10

#print axioms UHFT.EotWashPREMAndTerrestrialMetrology10.eotwash_wep_eta_symmetric_window
#print axioms UHFT.EotWashPREMAndTerrestrialMetrology10.yukawa_potential_pos_and_antitone
#print axioms UHFT.EotWashPREMAndTerrestrialMetrology10.prem_normal_mode_degeneracy_pos_odd
#print axioms UHFT.EotWashPREMAndTerrestrialMetrology10.igrf14_saa_minimum_below_contour
#print axioms UHFT.EotWashPREMAndTerrestrialMetrology10.schumann_ideal_mode_strict_mono
#print axioms UHFT.EotWashPREMAndTerrestrialMetrology10.schumann_empirical_spacing_below_40hz
#print axioms UHFT.EotWashPREMAndTerrestrialMetrology10.beyond_epica_mpt_period_ratio_gt_two
#print axioms UHFT.EotWashPREMAndTerrestrialMetrology10.interferometer_strain_floor_antitone
#print axioms UHFT.EotWashPREMAndTerrestrialMetrology10.torsion_balance_quadrature_noise_floor
#print axioms UHFT.EotWashPREMAndTerrestrialMetrology10.eotwash_prem_metrology_canonical_closure
