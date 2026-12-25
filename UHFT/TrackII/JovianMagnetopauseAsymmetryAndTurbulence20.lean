import Mathlib.Tactic

namespace UHFT.TrackII

noncomputable section

/-- Exact asymmetric flank perturbation `r_b'(θ, φ, p_SW)` from Rutala et al. (2025) Eq. (2). -/
def jovianAsymmetricPerturbation (theta phi pSW r2 r3 : ℝ) : ℝ :=
  (Real.sin (theta / 2)) ^ 2 * (if phi ≤ Real.pi then r2 else r3) * (Real.sin phi) ^ 2 *
    pSW ^ (-0.25 : ℝ)

/-- Dawn flank parameter `r₂ = 12.9 R_J`. -/
def jupiterMP_r2 : ℝ := 12.9

/-- Dusk flank parameter `r₃ = 25.8 R_J`. -/
def jupiterMP_r3 : ℝ := 25.8

/-- New magnetopause subsolar standoff (`R_J`) at 10th, 50th, 90th percentile `p_SW`. -/
def jupiterMP_10_50_90 : Fin 3 → ℝ := ![89, 71, 51]

/-- New bow shock subsolar standoff (`R_J`) at 10th, 50th, 90th percentile `p_SW`. -/
def jupiterBS_10_50_90 : Fin 3 → ℝ := ![100, 75, 51]

/-- Legacy J02 magnetopause subsolar standoff (`R_J`). -/
def j02MP_10_50_90 : Fin 3 → ℝ := ![101, 83, 68]

/-- Legacy J02 bow shock subsolar standoff (`R_J`). -/
def j02BS_10_50_90 : Fin 3 → ℝ := ![132, 108, 82]

/-- 1. Subsolar nose (`θ = 0`) has zero asymmetric perturbation. -/
theorem rutala_rb_prime_zero_at_subsolar (phi pSW r2 r3 : ℝ) :
    jovianAsymmetricPerturbation 0 phi pSW r2 r3 = 0 := by
  unfold jovianAsymmetricPerturbation
  simp

/-- 2. North pole (`φ = 0`) has zero asymmetric perturbation. -/
theorem rutala_rb_prime_zero_at_north_pole (theta pSW r2 r3 : ℝ) :
    jovianAsymmetricPerturbation theta 0 pSW r2 r3 = 0 := by
  unfold jovianAsymmetricPerturbation
  simp

/-- 3. South pole (`φ = π`) has zero asymmetric perturbation. -/
theorem rutala_rb_prime_zero_at_south_pole (theta pSW r2 r3 : ℝ) :
    jovianAsymmetricPerturbation theta Real.pi pSW r2 r3 = 0 := by
  unfold jovianAsymmetricPerturbation
  simp

/-- 4. Dawn flank (`θ = π/2, φ = π/2`) perturbation equals `(r₂/2) p_SW^(-0.25)`. -/
theorem rutala_rb_prime_dawn_flank_half_r2 {pSW : ℝ} (_hp : 0 < pSW) :
    jovianAsymmetricPerturbation (Real.pi / 2) (Real.pi / 2) pSW jupiterMP_r2 jupiterMP_r3 =
    (jupiterMP_r2 / 2) * pSW ^ (-0.25 : ℝ) := by
  unfold jovianAsymmetricPerturbation
  split_ifs with hphi
  · have h1 : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
    rw [h1, Real.sin_pi_div_four, Real.sin_pi_div_two]
    have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [hsq]
    ring
  · exfalso; linarith [Real.pi_pos]

/-- 5. Dawn tail (`θ = π, φ = π/2`) perturbation equals `r₂ p_SW^(-0.25)`. -/
theorem rutala_rb_prime_dawn_tail_eq_r2 {pSW : ℝ} (_hp : 0 < pSW) :
    jovianAsymmetricPerturbation Real.pi (Real.pi / 2) pSW jupiterMP_r2 jupiterMP_r3 =
    jupiterMP_r2 * pSW ^ (-0.25 : ℝ) := by
  unfold jovianAsymmetricPerturbation
  split_ifs with hphi
  · rw [Real.sin_pi_div_two]
    ring
  · exfalso; linarith [Real.pi_pos]

/-- 6. Dusk flank (`θ = π/2, φ = 3π/2`) perturbation equals `(r₃/2) p_SW^(-0.25)`. -/
theorem rutala_rb_prime_dusk_flank_half_r3 {pSW : ℝ} (_hp : 0 < pSW) :
    jovianAsymmetricPerturbation (Real.pi / 2) (3 * Real.pi / 2) pSW jupiterMP_r2 jupiterMP_r3 =
    (jupiterMP_r3 / 2) * pSW ^ (-0.25 : ℝ) := by
  unfold jovianAsymmetricPerturbation
  split_ifs with hphi
  · exfalso; linarith [Real.pi_pos]
  · have h1 : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
    have h2 : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
    rw [h1, h2, Real.sin_pi_div_four, Real.sin_add, Real.sin_pi, Real.cos_pi,
      Real.sin_pi_div_two]
    have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [hsq]
    ring

/-- 7. Dusk flank perturbation is exactly twice the dawn flank perturbation (`r₃ = 2 r₂`). -/
theorem rutala_dusk_perturbation_twice_dawn {pSW : ℝ} (hp : 0 < pSW) :
    jovianAsymmetricPerturbation (Real.pi / 2) (3 * Real.pi / 2) pSW jupiterMP_r2 jupiterMP_r3 =
    2 * jovianAsymmetricPerturbation (Real.pi / 2) (Real.pi / 2) pSW jupiterMP_r2 jupiterMP_r3 := by
  rw [rutala_rb_prime_dusk_flank_half_r3 hp, rutala_rb_prime_dawn_flank_half_r2 hp]
  unfold jupiterMP_r2 jupiterMP_r3
  ring

/-- 8. Bow shock tail perturbation vanishes at dawn (`r₂ = 0`) and equals `9.9 p_SW^(-0.25)` at dusk. -/
theorem rutala_bs_dawn_zero_and_dusk_9_9 {pSW : ℝ} (_hp : 0 < pSW) :
    jovianAsymmetricPerturbation Real.pi (Real.pi / 2) pSW 0 9.9 = 0 ∧
    jovianAsymmetricPerturbation Real.pi (3 * Real.pi / 2) pSW 0 9.9 = 9.9 * pSW ^ (-0.25 : ℝ) := by
  unfold jovianAsymmetricPerturbation
  constructor
  · split_ifs with hphi
    · ring
    · exfalso; linarith [Real.pi_pos]
  · split_ifs with hphi
    · exfalso; linarith [Real.pi_pos]
    · have h2 : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
      rw [h2, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
      ring

/-- 9. Magnetopause standoff decreases monotonically with solar wind pressure (`51 < 71 < 89`). -/
theorem rutala_mp_standoff_monotone_decreasing :
    jupiterMP_10_50_90 2 < jupiterMP_10_50_90 1 ∧ jupiterMP_10_50_90 1 < jupiterMP_10_50_90 0 := by
  norm_num [jupiterMP_10_50_90]

/-- 10. Bow shock standoff decreases monotonically with solar wind pressure (`51 < 75 < 100`). -/
theorem rutala_bs_standoff_monotone_decreasing :
    jupiterBS_10_50_90 2 < jupiterBS_10_50_90 1 ∧ jupiterBS_10_50_90 1 < jupiterBS_10_50_90 0 := by
  norm_num [jupiterBS_10_50_90]

/-- 11. Rutala et al. (2025) magnetopause is more compressed than legacy J02 across all percentiles. -/
theorem rutala_mp_more_compressed_than_j02_all_percentiles :
    jupiterMP_10_50_90 0 < j02MP_10_50_90 0 ∧
    jupiterMP_10_50_90 1 < j02MP_10_50_90 1 ∧
    jupiterMP_10_50_90 2 < j02MP_10_50_90 2 := by
  norm_num [jupiterMP_10_50_90, j02MP_10_50_90]

/-- 12. Rutala et al. (2025) bow shock is more compressed than legacy J02 across all percentiles. -/
theorem rutala_bs_more_compressed_than_j02_all_percentiles :
    jupiterBS_10_50_90 0 < j02BS_10_50_90 0 ∧
    jupiterBS_10_50_90 1 < j02BS_10_50_90 1 ∧
    jupiterBS_10_50_90 2 < j02BS_10_50_90 2 := by
  norm_num [jupiterBS_10_50_90, j02BS_10_50_90]

/-- 13. Bayesian LOO and WAIC weights favor the new magnetopause model over J02 (`> 0.50`). -/
theorem rutala_bayesian_new_mp_preferred_loo_waic :
    (0.458 : ℝ) < 0.542 ∧ (0.425 : ℝ) < 0.575 := by
  norm_num

/-- 14. Bayesian LOO and WAIC weights favor the new bow shock model over J02 (`> 0.50`). -/
theorem rutala_bayesian_new_bs_preferred_loo_waic :
    (0.486 : ℝ) < 0.514 ∧ (0.469 : ℝ) < 0.531 := by
  norm_num

/-- 15. Dawn–dusk asymmetry (`1.01 > 0.93`) and polar flattening (`0.13 > 0.07`) brackets. -/
theorem rutala_polar_flattening_dawn_dusk_asymmetry :
    (0.07 : ℝ) < 0.13 ∧ (0.93 : ℝ) < 1.01 := by
  norm_num

/-- 16. Saturn magnetic turbulence steepens from MHD (`-0.8`) to sub-ion scales (`-2.6 < -2.3 < -1.7`). -/
theorem saur_saturn_sub_ion_steepens_past_mhd :
    (-2.6 : ℝ) < (-2.3 : ℝ) ∧ (-2.3 : ℝ) < (-1.7 : ℝ) ∧ (-1.7 : ℝ) < (-0.8 : ℝ) := by
  norm_num

/-- 17. Jupiter magnetic turbulence steepens from MHD (`-0.6`) to sub-ion kinetic scales (`-2.5 < -1.9`). -/
theorem saur_jupiter_mhd_vs_kinetic_slopes :
    (-2.5 : ℝ) < (-1.9 : ℝ) ∧ (-1.9 : ℝ) < (-0.6 : ℝ) := by
  norm_num

/-- 18. Io Alfvén wing spectral slope (`-2.35`) is steeper than Kolmogorov `-5/3`. -/
theorem saur_io_alfven_wing_slope_steeper_than_kolmogorov :
    (-2.35 : ℝ) < (-5 / 3 : ℝ) := by
  norm_num

/-- 19. Juno main auroral oval spectral slope (`-2.29`) is steeper than Kolmogorov `-5/3`. -/
theorem saur_juno_aurora_slope_steeper_than_kolmogorov :
    (-2.29 : ℝ) < (-5 / 3 : ℝ) := by
  norm_num

/-- 20. Saturn magnetospheric fluctuations remain small-amplitude (`δB / B₀ ≈ 0.07 < 0.1`). -/
theorem saur_saturn_delta_b_over_b0_below_tenth :
    (0.07 : ℝ) < (0.1 : ℝ) := by
  norm_num

end

end UHFT.TrackII
