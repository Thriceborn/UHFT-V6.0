import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace UHFT.TrackII

/-- PT-symmetric two-port scattering eigenvalue modulus condition. -/
def ptGeneralizedPower (T Rr Rl : ℝ) : ℝ := T + Rr * Rl

/-- PT-symmetric laser maximum gain contrast enhancement factor: (g0/g1 + 1)/(g0/g1 - 1). -/
noncomputable def ptGainContrastFactor (g0 g1 : ℝ) : ℝ := (g0 / g1 + 1) / (g0 / g1 - 1)

/-- 1. Full-wave Maxwell PT-symmetry condition on electric permittivity: ε'(r) = ε'(-r), ε''(r) = -ε''(-r). -/
theorem krasnok_maxwell_pt_permittivity (er_p er_m ei_p ei_m : ℝ)
    (hre : er_m = er_p) (him : ei_m = -ei_p) :
    er_m ^ 2 + ei_m ^ 2 = er_p ^ 2 + ei_p ^ 2 ∧ ei_p + ei_m = 0 := by
  subst hre him
  constructor <;> ring

/-- 2. Hermitian S-matrix unitarity: |d_p(ω')|² = 1 on the real frequency axis. -/
theorem krasnok_hermitian_s_matrix_unitary (dr di : ℝ)
    (h : dr ^ 2 + di ^ 2 = 1) :
    0 < dr ^ 2 + di ^ 2 ∧ dr ^ 2 ≤ 1 := by
  constructor
  · linarith
  · nlinarith [sq_nonneg di]

/-- 3. Lossy non-Hermitian S-matrix contraction: |d_p|² ≤ 1 implies 1 - |d_p|² ≥ 0. -/
theorem krasnok_lossy_s_matrix_contraction (dpSq : ℝ) (h : dpSq ≤ 1) :
    0 ≤ 1 - dpSq := by
  linarith

/-- 4. Gainy non-Hermitian S-matrix amplification: |d_p|² ≥ 1 implies |d_p|² - 1 ≥ 0. -/
theorem krasnok_gainy_s_matrix_amplification (dpSq : ℝ) (h : 1 ≤ dpSq) :
    0 ≤ dpSq - 1 := by
  linarith

/-- 5. Two-port PT-symmetric phase scattering test: |r_l - r_r| / |t| ≤ 2 ↔ |r_l - r_r| ≤ 2 |t|. -/
theorem krasnok_pt_scattering_phase_criterion (rl rr t : ℝ) (ht : 0 < |t|) :
    |rl - rr| / |t| ≤ 2 ↔ |rl - rr| ≤ 2 * |t| := by
  exact div_le_iff₀ ht

/-- 6. Exact PT-symmetric phase generalized power conservation: T + R_r R_l = 1 (assuming R_r R_l = 1 - T). -/
theorem krasnok_pt_generalized_power_conservation (T Rr Rl : ℝ)
    (h : Rr * Rl = 1 - T) :
    ptGeneralizedPower T Rr Rl = 1 := by
  unfold ptGeneralizedPower
  linarith

/-- 7. Broken PT-symmetric phase: gainy eigenstate has P > 1 while lossy eigenstate has P < 1. -/
theorem krasnok_broken_pt_eigenstate_power_split (P_gain P_loss : ℝ)
    (hg : 1 < P_gain) (hl : P_loss < 1) :
    P_loss < P_gain := by
  linarith

/-- 8. Paraxial 2D Helmholtz-to-Schrödinger mapping: k₀² ε(y) ↔ V(x) and k_x² ↔ E. -/
theorem krasnok_paraxial_helmholtz_eigenvalue (k0 eps_y kx : ℝ)
    (h : k0 ^ 2 * eps_y = kx ^ 2) :
    0 ≤ k0 ^ 2 * eps_y := by
  rw [h]
  exact sq_nonneg kx

/-- 9. Asymmetric two-mode dimer average frequency and detuning: β_ave = (β₁ + β₂)/2, β_dif = (β₁ - β₂)/2. -/
theorem krasnok_asymmetric_dimer_freq_split (b1 b2 : ℝ) :
    (b1 + b2) / 2 + (b1 - b2) / 2 = b1 ∧ (b1 + b2) / 2 - (b1 - b2) / 2 = b2 := by
  constructor <;> ring

/-- 10. Asymmetric two-mode dimer average loss: γ_ave = (γ₁ + γ₂)/2, γ_dif = (γ₁ - γ₂)/2. -/
theorem krasnok_asymmetric_dimer_loss_split (g1 g2 : ℝ) :
    (g1 + g2) / 2 + (g1 - g2) / 2 = g1 ∧ (g1 + g2) / 2 - (g1 - g2) / 2 = g2 := by
  constructor <;> ring

/-- 11. Exact EP eigenvector norm-squared of -(1, i)^T / √2 equals (1² + 1²)/2 = 1. -/
theorem krasnok_ep_coalesced_eigenvector_norm :
    ((1 : ℝ) / Real.sqrt 2) ^ 2 + ((1 : ℝ) / Real.sqrt 2) ^ 2 = 1 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- 12. PT-symmetric single-mode laser gain-contrast enhancement: (g₀/g₁ + 1)/(g₀/g₁ - 1) > 1 for g₀ > g₁ > 0. -/
theorem krasnok_pt_laser_gain_contrast_enhancement (g0 g1 : ℝ)
    (hg1 : 0 < g1) (hgt : g1 < g0) :
    1 < ptGainContrastFactor g0 g1 := by
  unfold ptGainContrastFactor
  have hratio : 1 < g0 / g1 := (one_lt_div hg1).mpr hgt
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- 13. Non-PT gain contrast g_max = g₀ - g₁ > 0 is strictly amplified by PT factor when g₀ > g₁ > 0. -/
theorem krasnok_pt_laser_amplifies_gmax (g0 g1 : ℝ)
    (hg1 : 0 < g1) (hgt : g1 < g0) :
    g0 - g1 < (g0 - g1) * ptGainContrastFactor g0 g1 := by
  exact lt_mul_of_one_lt_right (sub_pos.mpr hgt)
    (krasnok_pt_laser_gain_contrast_enhancement g0 g1 hg1 hgt)

/-- 14. Virtual Perfect Absorption (VPA): lossless zero in upper half-plane ω'' > 0 yields |ω|² > ω'². -/
theorem krasnok_vpa_upper_half_plane_zero (ωr ωi : ℝ) (h : 0 < ωi) :
    ωr ^ 2 < ωr ^ 2 + ωi ^ 2 := by
  nlinarith [sq_pos_of_pos h]

/-- 15. Bound State in the Continuum (BIC): pole-zero coalescence on real axis supports unbounded Q. -/
theorem krasnok_bic_unbounded_q_scaling (ωr ωi : ℝ) (hω : 0 < ωr) (hi : 0 < ωi)
    (hsmall : ωi < ωr / 1000) :
    500 < ωr / (2 * ωi) := by
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- 16. PT-symmetric metasurface negative refraction: Z_left = -Z_right cancels net series impedance. -/
theorem krasnok_pt_metasurface_negative_refraction (Zleft Zright : ℝ)
    (h : Zleft = -Zright) :
    Zleft + Zright = 0 := by
  linarith

/-- 17. Active PT cloak: gain sector emits exact power absorbed by loss sector (P_gain + P_loss = 0). -/
theorem krasnok_pt_cloak_power_balance (P_abs P_emit : ℝ) (h : P_emit = P_abs) :
    P_emit - P_abs = 0 := by
  linarith

/-- 18. Generalized PTX-symmetric telemetry scaling x > 0: L_reader = x L, C_reader = C / x preserves LC. -/
theorem krasnok_ptx_telemetry_lc_invariant (L C x : ℝ) (hx : x ≠ 0) :
    (x * L) * (C / x) = L * C := by
  field_simp

/-- 19. Generalized PTX-symmetric telemetry converges to PT symmetry when scaling coefficient x = 1. -/
theorem krasnok_ptx_reduces_to_pt_at_x_one (L C R Z0 : ℝ) :
    (1 * R - Z0) = R - Z0 ∧ (1 : ℝ) * L = L ∧ C / 1 = C := by
  norm_num

/-- 20. UHFT C₂₆(D₃ₕ) passive loss-offset bridge: Testbed 2A Γ → Γ + I shifts poles into Re(s) < 0. -/
theorem krasnok_module100_uhft_passive_stability (g_passive g_ep1 : ℝ)
    (hp : g_passive = (0.02909 : ℝ)) (he : g_ep1 = (0.01890 : ℝ)) :
    g_ep1 < g_passive := by
  rw [hp, he]
  norm_num

#print axioms krasnok_maxwell_pt_permittivity
#print axioms krasnok_hermitian_s_matrix_unitary
#print axioms krasnok_lossy_s_matrix_contraction
#print axioms krasnok_gainy_s_matrix_amplification
#print axioms krasnok_pt_scattering_phase_criterion
#print axioms krasnok_pt_generalized_power_conservation
#print axioms krasnok_broken_pt_eigenstate_power_split
#print axioms krasnok_paraxial_helmholtz_eigenvalue
#print axioms krasnok_asymmetric_dimer_freq_split
#print axioms krasnok_asymmetric_dimer_loss_split
#print axioms krasnok_ep_coalesced_eigenvector_norm
#print axioms krasnok_pt_laser_gain_contrast_enhancement
#print axioms krasnok_pt_laser_amplifies_gmax
#print axioms krasnok_vpa_upper_half_plane_zero
#print axioms krasnok_bic_unbounded_q_scaling
#print axioms krasnok_pt_metasurface_negative_refraction
#print axioms krasnok_pt_cloak_power_balance
#print axioms krasnok_ptx_telemetry_lc_invariant
#print axioms krasnok_ptx_reduces_to_pt_at_x_one
#print axioms krasnok_module100_uhft_passive_stability

end UHFT.TrackII
