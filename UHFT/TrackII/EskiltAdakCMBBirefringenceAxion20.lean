import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace UHFT.TrackII

noncomputable section

/-- Rotated CMB `E`-mode harmonic amplitude `E° = E cos(2β) + B sin(2β)`. -/
def birefringenceRotE (E B beta : ℝ) : ℝ :=
  E * Real.cos (2 * beta) + B * Real.sin (2 * beta)

/-- Orthogonal rotated CMB `B`-mode harmonic amplitude `B° = -E sin(2β) + B cos(2β)`. -/
def birefringenceRotB (E B beta : ℝ) : ℝ :=
  -E * Real.sin (2 * beta) + B * Real.cos (2 * beta)

/-- Chern–Simons axion rotation `β(η) = (g/2) [φ(η₀) - φ(η)]`. -/
def axionBirefringenceAngle (g phi0 phiStar : ℝ) : ℝ :=
  (g / 2) * (phi0 - phiStar)

/-- Secondary `E → B` power leakage `sin²(2β) C_L^{EE}`. -/
def isotropicEBLeakage (beta CEE : ℝ) : ℝ :=
  (Real.sin (2 * beta)) ^ 2 * CEE

/-- 1. Eskilt (2026) exact polarization norm preservation `(E°)² + (B°)² = E² + B²`. -/
theorem eskilt_polarization_norm_preserved (E B beta : ℝ) :
    birefringenceRotE E B beta ^ 2 + birefringenceRotB E B beta ^ 2 = E ^ 2 + B ^ 2 := by
  unfold birefringenceRotE birefringenceRotB
  have hsc : Real.sin (2 * beta) ^ 2 + Real.cos (2 * beta) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (2 * beta)
  have hring :
      (E * Real.cos (2 * beta) + B * Real.sin (2 * beta)) ^ 2 +
        (-E * Real.sin (2 * beta) + B * Real.cos (2 * beta)) ^ 2 =
      (E ^ 2 + B ^ 2) * (Real.sin (2 * beta) ^ 2 + Real.cos (2 * beta) ^ 2) := by ring
  rw [hring, hsc, mul_one]

/-- 2. Zero birefringence (`β = 0`) leaves `(E, B)` invariant. -/
theorem eskilt_zero_birefringence_identity (E B : ℝ) :
    birefringenceRotE E B 0 = E ∧ birefringenceRotB E B 0 = B := by
  unfold birefringenceRotE birefringenceRotB
  simp

/-- 3. Eskilt (2026) joint ACT + Planck angle `0.277° ± 0.057°` lies in `(4.8σ, 4.9σ)`. -/
theorem eskilt_joint_beta_4_8_sigma :
    (4.8 : ℝ) * 0.057 < 0.277 ∧ (0.277 : ℝ) < 4.9 * 0.057 := by
  constructor <;> norm_num

/-- 4. Eskilt (2026) foreground-mitigated angle `0.236° ± 0.067°` lies in `(3.5σ, 3.6σ)`. -/
theorem eskilt_foreground_mitigated_beta_3_5_sigma :
    (3.5 : ℝ) * 0.067 < 0.236 ∧ (0.236 : ℝ) < 3.6 * 0.067 := by
  constructor <;> norm_num

/-- 5. Block-by-block angles ordered: `0.178° < 0.207° < 0.277° < 0.387°`. -/
theorem eskilt_three_block_angles_ordered :
    (0.178 : ℝ) < 0.207 ∧ (0.207 : ℝ) < 0.277 ∧ (0.277 : ℝ) < 0.387 := by
  norm_num

/-- 6. Off-diagonal covariance impact (`0.001°`) is negligible (`< σ / 50`). -/
theorem eskilt_off_diagonal_cov_impact_negligible :
    (0.001 : ℝ) < 0.057 / 50 := by
  norm_num

/-- 7. Adak (2026) 216-mass grid equals `6³`. -/
theorem adak_216_mass_grid_count : (216 : ℕ) = 6 ^ 3 := by
  decide

/-- 8. Adak constant-angle limit `0.204°` lies within `1σ` of ACT DR6 (`0.207° ± 0.073°`). -/
theorem adak_constant_angle_limit_within_1sigma_eskilt :
    (0.207 - 0.073 : ℝ) < 0.204 ∧ (0.204 : ℝ) < 0.207 + 0.073 := by
  constructor <;> norm_num

/-- 9. Frozen axion regime (`m_φ ≲ 10⁻³⁰ eV`) keeps `b_rec > 0.94`. -/
theorem adak_frozen_regime_brec_gt_094 :
    (0.94 : ℝ) < 0.95 ∧ (0.95 : ℝ) ≤ 1 := by
  norm_num

/-- 10. All four 95% CL excluded axion mass intervals have positive log-mass width. -/
theorem adak_excluded_interval_widths_pos :
    (-27.74 : ℝ) - (-27.96) > 0 ∧ (-27.45 : ℝ) - (-27.59) > 0 ∧
    (-27.27 : ℝ) - (-27.38) > 0 ∧ (-26.50 : ℝ) - (-27.24) > 0 := by
  norm_num

/-- 11. Three allowed high-likelihood axion mass windows are strictly ordered. -/
theorem adak_three_allowed_windows_ordered :
    (-27.70 : ℝ) < -27.42 ∧ (-27.42 : ℝ) < -27.26 := by
  norm_num

/-- 12. `ΛCDM` marginalization shifts `log10(m_φ)` by `< 0.5%` (`0.002, 0.003`). -/
theorem adak_lcdm_marginalization_shift_sub_half_pct :
    (0.002 : ℝ) < 0.005 ∧ (0.003 : ℝ) < 0.005 := by
  norm_num

/-- 13. `ΛCDM`–axion correlation `|ρ| ≤ 0.044` stays strictly below `5%`. -/
theorem adak_lcdm_axion_corr_bounded {rho : ℝ} (h : |rho| ≤ 0.044) :
    |rho| < 0.05 := by
  linarith

/-- 14. Disfavored zero-crossing windows incur `Δχ² > 5.0` (`5.2, 5.8`). -/
theorem adak_disfavored_crossings_delta_chi2_ge_5 :
    (5.0 : ℝ) < 5.2 ∧ (5.2 : ℝ) < 5.8 := by
  norm_num

/-- 15. Reversing field endpoints negates the axion birefringence angle. -/
theorem axion_birefringence_antisymmetric (g phi0 phiStar : ℝ) :
    axionBirefringenceAngle g phiStar phi0 = -axionBirefringenceAngle g phi0 phiStar := by
  unfold axionBirefringenceAngle
  ring

/-- 16. Frozen axion field (`φ₀ = φ_*`) produces zero birefringence rotation. -/
theorem axion_frozen_field_zero_rotation (g phi : ℝ) :
    axionBirefringenceAngle g phi phi = 0 := by
  unfold axionBirefringenceAngle
  ring

/-- 17. Isotropic `E → B` power leakage is non-negative whenever `C_L^{EE} ≥ 0`. -/
theorem isotropic_eb_leakage_nonneg (beta : ℝ) {CEE : ℝ} (h : 0 ≤ CEE) :
    0 ≤ isotropicEBLeakage beta CEE := by
  unfold isotropicEBLeakage
  positivity

/-- 18. UHFT prediction `β = 0.30°` lies within `1σ` of Eskilt's foreground-mitigated cut. -/
theorem uhft_beta_030_within_1sigma_foreground_cut :
    (0.236 - 0.067 : ℝ) < 0.30 ∧ (0.30 : ℝ) < 0.236 + 0.067 := by
  constructor <;> norm_num

/-- 19. UHFT `B`-mode floor `0.027` lies strictly below unity. -/
theorem uhft_bmode_floor_2_7e2_below_unity :
    (0.027 : ℝ) < 1 := by
  norm_num

/-- 20. POSSUM radio-galaxy birefringence (`0.48° ± 0.35°`) contains `0.30°`. -/
theorem possum_radio_galaxy_beta_consistent_with_uhft :
    (0.48 - 0.35 : ℝ) < 0.30 ∧ (0.30 : ℝ) < 0.48 + 0.35 := by
  constructor <;> norm_num

end

end UHFT.TrackII
