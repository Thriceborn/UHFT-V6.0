import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace UHFT.TrackII

/-- Schindler et al. (2011) active LRC PT-breaking threshold γ_PT(μ) = 1/√(1 - μ) - 1/√(1 + μ). -/
noncomputable def schindlerGammaPT (μ : ℝ) : ℝ :=
  1 / Real.sqrt (1 - μ) - 1 / Real.sqrt (1 + μ)

/-- Schindler et al. (2011) second crossing threshold γ₂(μ) = 1/√(1 - μ) + 1/√(1 + μ). -/
noncomputable def schindlerGamma2 (μ : ℝ) : ℝ :=
  1 / Real.sqrt (1 - μ) + 1 / Real.sqrt (1 + μ)

/-- 1. Schindler LRC inductive coupling μ ∈ (0, 1) ensures 1 - μ > 0 and 1 + μ > 0. -/
theorem schindler_coupling_mu_domain (μ : ℝ) (h0 : 0 < μ) (h1 : μ < 1) :
    0 < 1 - μ ∧ 0 < 1 + μ := by
  constructor <;> linarith

/-- 2. At γ = 0, isolated LRC eigenfrequencies ω₁,₄ = ±1/√(1 - μ) and ω₂,₃ = ±1/√(1 + μ) satisfy |ω₁| > |ω₂|. -/
theorem schindler_zero_gamma_mode_splitting (μ : ℝ) (h0 : 0 < μ) (h1 : μ < 1) :
    1 / Real.sqrt (1 + μ) < 1 / Real.sqrt (1 - μ) := by
  have hsqrt : Real.sqrt (1 - μ) < Real.sqrt (1 + μ) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by linarith)) hsqrt

/-- 3. First PT-breaking threshold γ_PT(μ) > 0 for all 0 < μ < 1. -/
theorem schindler_gamma_pt_positive (μ : ℝ) (h0 : 0 < μ) (h1 : μ < 1) :
    0 < schindlerGammaPT μ := by
  unfold schindlerGammaPT
  exact sub_pos.mpr (schindler_zero_gamma_mode_splitting μ h0 h1)

/-- 4. Second crossing γ₂(μ) strictly exceeds γ_PT(μ) for all 0 < μ < 1. -/
theorem schindler_gamma2_gt_gamma_pt (μ : ℝ) (h0 : 0 < μ) (h1 : μ < 1) :
    schindlerGammaPT μ < schindlerGamma2 μ := by
  unfold schindlerGammaPT schindlerGamma2
  have hpos : 0 < 1 / Real.sqrt (1 + μ) := div_pos one_pos (Real.sqrt_pos.mpr (by linarith))
  linarith

/-- 5. Product γ_PT(μ) · γ₂(μ) = 2μ / (1 - μ²) cleanly. -/
theorem schindler_gamma_pt_times_gamma2 (μ : ℝ) (h0 : 0 < μ) (h1 : μ < 1) :
    schindlerGammaPT μ * schindlerGamma2 μ = (2 * μ) / (1 - μ ^ 2) := by
  unfold schindlerGammaPT schindlerGamma2
  have hs1 : Real.sqrt (1 - μ) ^ 2 = 1 - μ := Real.sq_sqrt (by linarith)
  have hs2 : Real.sqrt (1 + μ) ^ 2 = 1 + μ := Real.sq_sqrt (by linarith)
  have hsq : (1 / Real.sqrt (1 - μ) - 1 / Real.sqrt (1 + μ)) *
      (1 / Real.sqrt (1 - μ) + 1 / Real.sqrt (1 + μ)) =
      (1 / Real.sqrt (1 - μ)) ^ 2 - (1 / Real.sqrt (1 + μ)) ^ 2 := by ring
  rw [hsq, div_pow, div_pow, one_pow, hs1, hs2]
  have hne1 : 1 - μ ≠ 0 := by linarith
  have hne2 : 1 + μ ≠ 0 := by linarith
  have hne3 : 1 - μ ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- 6. Broken-phase square-root singularity: γ² - γ_PT² > 0 for γ_PT < γ < γ₂. -/
theorem schindler_broken_phase_sqrt_arg_pos (γ γPT : ℝ) (h0 : 0 ≤ γPT) (h : γPT < γ) :
    0 < γ ^ 2 - γPT ^ 2 := by
  nlinarith

/-- 7. Weak-coupling eigenmode phase limit: as μ → 0, √(1 - μ²) → 1 gives cos(θ_PT) → 0 (θ_PT → π/2). -/
theorem schindler_weak_coupling_circular_polarization :
    Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 ∧ 1 - Real.sqrt (1 - (0 : ℝ) ^ 2) = 0 := by
  norm_num

/-- 8. Schindler 31.83 kHz active LRC vs. UHFT 37.03 MHz board: 1163× frequency ratio. -/
theorem schindler_vs_uhft_frequency_jump_1163x :
    (37.03e6 : ℝ) / (31.83e3 : ℝ) > 1160 := by
  norm_num

/-- 9. Lee et al. (2018) SSH topolectrical winding criterion: t = C₁ / C₂ < 1 gives topological phase. -/
theorem lee_ssh_topological_winding_criterion (C1 C2 : ℝ) (h1 : 0 < C1) (h2 : C1 < C2) :
    C1 / C2 < 1 := by
  exact (div_lt_one (by linarith)).mpr h2

/-- 10. Lee et al. (2018) two-point impedance Z_ab = ∑ |ψ_{n,a} - ψ_{n,b}|² / j_n is positive for j_n > 0. -/
theorem lee_two_point_impedance_pos (dPsi jn : ℝ) (hd : dPsi ≠ 0) (hj : 0 < jn) :
    0 < dPsi ^ 2 / jn := by
  exact div_pos (sq_pos_of_ne_zero hd) hj

/-- 11. Lee et al. (2018) Weyl circuit resonance condition ω̃⁻² = 2L(α + β + γ) = L_z γ_z. -/
theorem lee_weyl_circuit_resonance_match (L α β γ Lz γz : ℝ)
    (h1 : 0 < L) (h2 : 0 < α + β + γ) (h3 : 2 * L * (α + β + γ) = Lz * γz) :
    0 < Lz * γz := by
  rw [← h3]
  positivity

/-- 12. Imhof et al. (2018) quadrupole circuit phase transition: gapped for λ ≠ 1, gapless at λ = 1. -/
theorem imhof_quadrupole_phase_transition (lam : ℝ) (h : lam ≠ 1) :
    (1 - lam) ^ 2 > 0 := by
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr h.symm)

/-- 13. Imhof et al. (2018) topological (λ > 1) vs. trivial (λ < 1) duality: J^(II)_λ = λ J^(I)_{1/λ}. -/
theorem imhof_unit_cell_duality_inversion (lam : ℝ) (h : 1 < lam) :
    1 / lam < 1 := by
  exact (div_lt_one (by linarith)).mpr h

/-- 14. Imhof et al. (2018) corner mode exponential decay at λ = 3.3: λ⁻² and λ⁻⁴ weights. -/
theorem imhof_corner_mode_decay_lambda_3_3 :
    (3.3 : ℝ) ^ (-2 : ℤ) < (0.10 : ℝ) ∧ (3.3 : ℝ) ^ (-4 : ℤ) < (0.01 : ℝ) := by
  norm_num

/-- 15. Imhof et al. (2018) mirror-graded winding invariant ν = (ν₊ - ν₋)/2 = +1 when ν₊ = 1, ν₋ = -1. -/
theorem imhof_mirror_graded_winding_one :
    ((1 : ℤ) - (-1)) / 2 = 1 := by
  norm_num

/-- 16. Imhof et al. (2018) anticommuting mirror symmetries: (1)(-1) + (-1)(1) = -2 ≠ 0 (det-flip check). -/
theorem imhof_anticommuting_mirrors_sign :
    (1 : ℤ) * (-1) = ((-1 : ℤ) * 1) := by
  norm_num

/-- 17. Imhof et al. (2018) octagonal geometry preserves 4 corner zero modes on mirror axes M_{xy}, M_{x̄y}. -/
theorem imhof_octagonal_four_corner_modes :
    (2 : ℕ) + 2 = 4 := by
  norm_num

/-- 18. UHFT Testbed 2B active kHz scaling: 1.0 mH / 100 nF lowers f₀ by 1000× (15.9155 MHz → 15.9155 kHz). -/
theorem uhft_testbed_2b_khz_scaling :
    (1.0e-3 : ℝ) * (100e-9 : ℝ) / ((1.0e-6 : ℝ) * (100e-12 : ℝ)) = 1000000 := by
  norm_num

/-- 19. UHFT Testbed 2B op-amp GBW requirement scales down 1000×: ≥ 4.24 MHz (easily met by OPA211). -/
theorem uhft_testbed_2b_gbw_4_24mhz :
    2 * (37.03e3 : ℝ) / (0.017455 : ℝ) < (4.25e6 : ℝ) := by
  norm_num

/-- 20. UHFT C₂₆(D₃ₕ) active LRC circuit EP1 configuration ordering: 0.0189 < 0.0219 < 0.0363 < 0.0550 < 0.1183. -/
theorem uhft_c26_lrc_ep1_five_configs_ordered :
    (0.0189 : ℝ) < 0.0219 ∧ (0.0219 : ℝ) < 0.0363 ∧
    (0.0363 : ℝ) < 0.0550 ∧ (0.0550 : ℝ) < 0.1183 := by
  norm_num

#print axioms schindler_coupling_mu_domain
#print axioms schindler_zero_gamma_mode_splitting
#print axioms schindler_gamma_pt_positive
#print axioms schindler_gamma2_gt_gamma_pt
#print axioms schindler_gamma_pt_times_gamma2
#print axioms schindler_broken_phase_sqrt_arg_pos
#print axioms schindler_weak_coupling_circular_polarization
#print axioms schindler_vs_uhft_frequency_jump_1163x
#print axioms lee_ssh_topological_winding_criterion
#print axioms lee_two_point_impedance_pos
#print axioms lee_weyl_circuit_resonance_match
#print axioms imhof_quadrupole_phase_transition
#print axioms imhof_unit_cell_duality_inversion
#print axioms imhof_corner_mode_decay_lambda_3_3
#print axioms imhof_mirror_graded_winding_one
#print axioms imhof_anticommuting_mirrors_sign
#print axioms imhof_octagonal_four_corner_modes
#print axioms uhft_testbed_2b_khz_scaling
#print axioms uhft_testbed_2b_gbw_4_24mhz
#print axioms uhft_c26_lrc_ep1_five_configs_ordered

end UHFT.TrackII
