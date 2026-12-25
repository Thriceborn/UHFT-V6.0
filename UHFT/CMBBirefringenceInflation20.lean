import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.CMBBirefringenceInflation20

noncomputable def polePlateauNs (p N : ℝ) : ℝ :=
  1 - p / ((p - 1) * N)

noncomputable def polePlateauR (p alpha_p N : ℝ) : ℝ :=
  8 * alpha_p / (N ^ p)

noncomputable def birefringenceLeakageBB (beta_rad d_EE : ℝ) : ℝ :=
  (Real.sin (2 * beta_rad)) ^ 2 * d_EE

noncomputable def rotatedEB (beta_rad d_EE d_BB : ℝ) : ℝ :=
  (1 / 2) * Real.sin (4 * beta_rad) * (d_EE - d_BB)

noncomputable def rotatedEE (beta_rad d_EE d_BB : ℝ) : ℝ :=
  (Real.cos (2 * beta_rad)) ^ 2 * d_EE + (Real.sin (2 * beta_rad)) ^ 2 * d_BB

noncomputable def rotatedBB (beta_rad d_EE d_BB : ℝ) : ℝ :=
  (Real.sin (2 * beta_rad)) ^ 2 * d_EE + (Real.cos (2 * beta_rad)) ^ 2 * d_BB

-- 1. At p = 3, the pole-plateau spectral index simplifies to 1 - 3 / (2 * N)
theorem pole_plateau_p3_ns_formula (N : ℝ) (hN : N ≠ 0) :
    polePlateauNs 3 N = 1 - 3 / (2 * N) := by
  have _ := hN
  unfold polePlateauNs
  have h : (3 : ℝ) - 1 = 2 := by norm_num
  rw [h]

-- 2. For p > 1 and N > 0, the pole-plateau spectral index is strictly red-tilted (n_s < 1)
theorem pole_plateau_red_tilt (p N : ℝ) (hp : 1 < p) (hN : 0 < N) :
    polePlateauNs p N < 1 := by
  unfold polePlateauNs
  have hp1 : 0 < p - 1 := by linarith
  have hden : 0 < (p - 1) * N := mul_pos hp1 hN
  have hfrac : 0 < p / ((p - 1) * N) := div_pos (by linarith) hden
  linarith

-- 3. At N = 56.35 e-folds and p = 3, n_s lies strictly inside (0.9733, 0.9735)
theorem pole_plateau_desi_ns_window :
    let N : ℝ := 56.35
    (0.9733 : ℝ) < polePlateauNs 3 N ∧ polePlateauNs 3 N < 0.9735 := by
  intro N
  unfold polePlateauNs
  dsimp only [N]
  norm_num

-- 4. Exact antisymmetry of E-B cross-correlation under parity reversal (beta -> -beta)
theorem rotated_EB_parity_odd (beta_rad d_EE d_BB : ℝ) :
    rotatedEB (-beta_rad) d_EE d_BB = -rotatedEB beta_rad d_EE d_BB := by
  unfold rotatedEB
  have h : 4 * (-beta_rad) = -(4 * beta_rad) := by ring
  rw [h, Real.sin_neg]
  ring

-- 5. E-B cross-correlation vanishes identically when E and B spectra are equal (d_EE = d_BB)
theorem rotated_EB_vanishes_if_isotropic (beta_rad d : ℝ) :
    rotatedEB beta_rad d d = 0 := by
  unfold rotatedEB
  ring

-- 6. Tensor-to-scalar ratio r is strictly positive for positive alpha_p and N > 0
theorem pole_plateau_r_pos (p alpha_p N : ℝ) (ha : 0 < alpha_p) (hN : 0 < N) :
    0 < polePlateauR p alpha_p N := by
  unfold polePlateauR
  have hNp : 0 < N ^ p := Real.rpow_pos_of_pos hN p
  positivity

-- 7. Tensor-to-scalar ratio r is strictly increasing in alpha_p for N > 0
theorem pole_plateau_r_monotone_alpha (p alpha1 alpha2 N : ℝ)
    (hN : 0 < N) (hlt : alpha1 < alpha2) :
    polePlateauR p alpha1 N < polePlateauR p alpha2 N := by
  unfold polePlateauR
  have hNp : 0 < N ^ p := Real.rpow_pos_of_pos hN p
  exact div_lt_div_of_pos_right (by linarith) hNp

-- 8. At p = 3, N = 56.35, and alpha_p = 38.9, r lies strictly inside (0.0017, 0.0018)
theorem pole_plateau_p3_r_window :
    let N : ℝ := 56.35
    let alpha_p : ℝ := 38.9
    (0.0017 : ℝ) < polePlateauR 3 alpha_p N ∧ polePlateauR 3 alpha_p N < 0.0018 := by
  intro N alpha_p
  unfold polePlateauR
  dsimp only [N, alpha_p]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

-- 9. B-mode leakage is parity-even under birefringence angle reversal (beta -> -beta)
theorem birefringence_leakage_even (beta_rad d_EE : ℝ) :
    birefringenceLeakageBB (-beta_rad) d_EE = birefringenceLeakageBB beta_rad d_EE := by
  unfold birefringenceLeakageBB
  have h : 2 * (-beta_rad) = -(2 * beta_rad) := by ring
  rw [h, Real.sin_neg, neg_sq]

-- 10. Magnitude of rotated EB cross-spectrum is bounded by (1/2) * |d_EE - d_BB|
theorem rotated_EB_bounded (beta_rad d_EE d_BB : ℝ) :
    |rotatedEB beta_rad d_EE d_BB| ≤ (1 / 2) * |d_EE - d_BB| := by
  unfold rotatedEB
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsin : |Real.sin (4 * beta_rad)| ≤ 1 := Real.abs_sin_le_one _
  have hd : 0 ≤ |d_EE - d_BB| := abs_nonneg _
  nlinarith

-- 11. Total E + B polarization power is invariant under cosmic birefringence rotation
theorem birefringence_total_power_conserved (beta_rad d_EE d_BB : ℝ) :
    rotatedEE beta_rad d_EE d_BB + rotatedBB beta_rad d_EE d_BB = d_EE + d_BB := by
  unfold rotatedEE rotatedBB
  have hsc := Real.sin_sq_add_cos_sq (2 * beta_rad)
  have hcos : (Real.cos (2 * beta_rad)) ^ 2 = 1 - (Real.sin (2 * beta_rad)) ^ 2 := by
    linarith
  rw [hcos]
  ring

-- 12. Rotated E - B polarization gap scales by cos(4 * beta_rad)
theorem birefringence_polarization_gap_scaling (beta_rad d_EE d_BB : ℝ) :
    rotatedEE beta_rad d_EE d_BB - rotatedBB beta_rad d_EE d_BB =
      Real.cos (4 * beta_rad) * (d_EE - d_BB) := by
  unfold rotatedEE rotatedBB
  have h4 : 4 * beta_rad = 2 * (2 * beta_rad) := by ring
  conv_rhs => rw [h4, Real.cos_two_mul]
  have hsc := Real.sin_sq_add_cos_sq (2 * beta_rad)
  have hsin : (Real.sin (2 * beta_rad)) ^ 2 = 1 - (Real.cos (2 * beta_rad)) ^ 2 := by
    linarith
  rw [hsin]
  ring

-- 13. Spectral index n_s is strictly increasing with e-fold count N > 0 for p > 1
theorem pole_plateau_ns_monotone_N (p N1 N2 : ℝ)
    (hp : 1 < p) (hN1 : 0 < N1) (hlt : N1 < N2) :
    polePlateauNs p N1 < polePlateauNs p N2 := by
  unfold polePlateauNs
  have hp1 : 0 < p - 1 := by linarith
  have hden1 : 0 < (p - 1) * N1 := mul_pos hp1 hN1
  have hden_lt : (p - 1) * N1 < (p - 1) * N2 := mul_lt_mul_of_pos_left hlt hp1
  have hfrac : p / ((p - 1) * N2) < p / ((p - 1) * N1) :=
    div_lt_div_of_pos_left (by linarith) hden1 hden_lt
  linarith

-- 14. Tensor-to-scalar ratio r is strictly decreasing in e-fold count N > 0 for p > 0, alpha_p > 0
theorem pole_plateau_r_antitone_N (p alpha_p N1 N2 : ℝ)
    (hp : 0 < p) (ha : 0 < alpha_p) (hN1 : 0 < N1) (hlt : N1 < N2) :
    polePlateauR p alpha_p N2 < polePlateauR p alpha_p N1 := by
  unfold polePlateauR
  have hNp1 : 0 < N1 ^ p := Real.rpow_pos_of_pos hN1 p
  have hNp_lt : N1 ^ p < N2 ^ p := Real.rpow_lt_rpow (le_of_lt hN1) hlt hp
  exact div_lt_div_of_pos_left (by positivity) hNp1 hNp_lt

-- 15. Lyth-bound field-excursion proxy sqrt(r / 8) is strictly bounded for r < 0.002
theorem lyth_bound_sub_planckian_excursion (r : ℝ) (hr : r < 0.002) :
    Real.sqrt (r / 8) < Real.sqrt (0.002 / 8) := by
  by_cases hr0 : 0 ≤ r
  · exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  · have hneg : r / 8 ≤ 0 := by linarith
    rw [Real.sqrt_eq_zero_of_nonpos hneg]
    exact Real.sqrt_pos.mpr (by norm_num)

-- 16. E -> B birefringence leakage is non-negative for any non-negative E-mode power
theorem birefringence_leakage_nonneg (beta_rad d_EE : ℝ) (hd : 0 ≤ d_EE) :
    0 ≤ birefringenceLeakageBB beta_rad d_EE := by
  unfold birefringenceLeakageBB
  exact mul_nonneg (sq_nonneg _) hd

-- 17. E -> B birefringence leakage never exceeds the source E-mode power
theorem birefringence_leakage_bounded_by_EE (beta_rad d_EE : ℝ) (hd : 0 ≤ d_EE) :
    birefringenceLeakageBB beta_rad d_EE ≤ d_EE := by
  unfold birefringenceLeakageBB
  have h1 : (Real.sin (2 * beta_rad)) ^ 2 ≤ 1 := by
    have hsum := Real.sin_sq_add_cos_sq (2 * beta_rad)
    have hcos : 0 ≤ (Real.cos (2 * beta_rad)) ^ 2 := sq_nonneg _
    linarith
  calc (Real.sin (2 * beta_rad)) ^ 2 * d_EE
      ≤ 1 * d_EE := mul_le_mul_of_nonneg_right h1 hd
    _ = d_EE := one_mul d_EE

-- 18. Rotated E-mode power remains trapped between d_BB and d_EE when d_BB <= d_EE
theorem rotated_EE_bounded_between (beta_rad d_EE d_BB : ℝ) (hle : d_BB ≤ d_EE) :
    d_BB ≤ rotatedEE beta_rad d_EE d_BB ∧ rotatedEE beta_rad d_EE d_BB ≤ d_EE := by
  unfold rotatedEE
  have hsum := Real.sin_sq_add_cos_sq (2 * beta_rad)
  constructor
  · calc d_BB = (Real.cos (2 * beta_rad)) ^ 2 * d_BB + (Real.sin (2 * beta_rad)) ^ 2 * d_BB := by
          rw [← add_mul, add_comm, hsum, one_mul]
      _ ≤ (Real.cos (2 * beta_rad)) ^ 2 * d_EE + (Real.sin (2 * beta_rad)) ^ 2 * d_BB := by
          gcongr
  · calc (Real.cos (2 * beta_rad)) ^ 2 * d_EE + (Real.sin (2 * beta_rad)) ^ 2 * d_BB
      _ ≤ (Real.cos (2 * beta_rad)) ^ 2 * d_EE + (Real.sin (2 * beta_rad)) ^ 2 * d_EE := by
          gcongr
      _ = d_EE := by rw [← add_mul, add_comm, hsum, one_mul]

-- 19. Exact p = 3 pole-plateau scaling relation linking r directly to (1 - n_s)^3
theorem pole_plateau_p3_r_tilt_relation (alpha_p N : ℝ) (hN : 0 < N) :
    polePlateauR 3 alpha_p N = (64 * alpha_p / 27) * (1 - polePlateauNs 3 N) ^ 3 := by
  unfold polePlateauR polePlateauNs
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hNne : N ≠ 0 := hN.ne'
  field_simp [hNne]
  ring

-- 20. UHFT beta = 0.30 deg lies within 1-sigma of ACT+Planck (0.277 ± 0.057 deg)
--     and p = 3 pole-plateau r lies strictly below the 0.032 Planck/BICEP upper bound
theorem cmb_birefringence_and_r_observational_consistency :
    let beta_uhft : ℝ := 0.30
    let N : ℝ := 56.35
    let alpha_p : ℝ := 38.9
    |beta_uhft - 0.277| < 0.057 ∧ polePlateauR 3 alpha_p N < 0.032 := by
  intro beta_uhft N alpha_p
  unfold polePlateauR
  dsimp only [beta_uhft, N, alpha_p]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

#print axioms pole_plateau_p3_ns_formula
#print axioms pole_plateau_red_tilt
#print axioms pole_plateau_desi_ns_window
#print axioms rotated_EB_parity_odd
#print axioms rotated_EB_vanishes_if_isotropic
#print axioms pole_plateau_r_pos
#print axioms pole_plateau_r_monotone_alpha
#print axioms pole_plateau_p3_r_window
#print axioms birefringence_leakage_even
#print axioms rotated_EB_bounded
#print axioms birefringence_total_power_conserved
#print axioms birefringence_polarization_gap_scaling
#print axioms pole_plateau_ns_monotone_N
#print axioms pole_plateau_r_antitone_N
#print axioms lyth_bound_sub_planckian_excursion
#print axioms birefringence_leakage_nonneg
#print axioms birefringence_leakage_bounded_by_EE
#print axioms rotated_EE_bounded_between
#print axioms pole_plateau_p3_r_tilt_relation
#print axioms cmb_birefringence_and_r_observational_consistency

end UHFT.CMBBirefringenceInflation20
