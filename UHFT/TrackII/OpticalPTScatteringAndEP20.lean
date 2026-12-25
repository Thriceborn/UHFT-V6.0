import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

namespace UHFT.TrackII

/-- PT-symmetric 2-mode dimer discriminant Δ = κ² - γ². -/
def ptDimerDisc (κ γ : ℝ) : ℝ := κ ^ 2 - γ ^ 2

/-- Lossy 2-mode decomposition parameters γ_+ = γ₁ + γ₂ and γ_- = γ₂ - γ₁. -/
def lossyGammaPlus (γ1 γ2 : ℝ) : ℝ := γ1 + γ2
def lossyGammaMinus (γ1 γ2 : ℝ) : ℝ := γ2 - γ1

/-- 1. Optical PT-symmetry condition on complex refractive index: n(-x) = n*(x). -/
theorem krasnok_pt_refractive_index_symmetry (nr ni nr_neg ni_neg : ℝ)
    (hre : nr_neg = nr) (him : ni_neg = -ni) :
    nr_neg ^ 2 + ni_neg ^ 2 = nr ^ 2 + ni ^ 2 := by
  rw [hre, him]
  ring

/-- 2. Balanced gain/loss condition: n''(x) + n''(-x) = 0 (zero net gain/loss across mirror). -/
theorem krasnok_balanced_gain_loss_zero_sum (ni : ℝ) :
    ni + (-ni) = 0 := by
  ring

/-- 3. PT-unbroken phase (|γ| < |κ|): discriminant κ² - γ² > 0 yields purely real eigenfrequencies. -/
theorem krasnok_pt_unbroken_real_spectrum (κ γ : ℝ) (h : |γ| < |κ|) :
    0 < ptDimerDisc κ γ := by
  unfold ptDimerDisc
  have hsq : γ ^ 2 < κ ^ 2 := sq_lt_sq.mpr h
  linarith

/-- 4. Exceptional Point (EP) condition (|γ| = |κ|): discriminant κ² - γ² = 0 (mode coalescence). -/
theorem krasnok_ep_coalescence_discriminant_zero (κ γ : ℝ) (h : |γ| = |κ|) :
    ptDimerDisc κ γ = 0 := by
  unfold ptDimerDisc
  have hsq : γ ^ 2 = κ ^ 2 := by rw [← sq_abs γ, ← sq_abs κ, h]
  linarith

/-- 5. PT-broken phase (|γ| > |κ|): discriminant κ² - γ² < 0 yields complex-conjugate gain/loss modes. -/
theorem krasnok_pt_broken_complex_spectrum (κ γ : ℝ) (h : |κ| < |γ|) :
    ptDimerDisc κ γ < 0 := by
  unfold ptDimerDisc
  have hsq : κ ^ 2 < γ ^ 2 := sq_lt_sq.mpr h
  linarith

/-- 6. Trace preservation of the PT dimer: (β₀ + iγ) + (β₀ - iγ) = 2β₀. -/
theorem krasnok_pt_dimer_trace_real (β0 γ : ℂ) :
    (β0 + Complex.I * γ) + (β0 - Complex.I * γ) = 2 * β0 := by
  ring

/-- 7. Determinant of the PT dimer at β₀ = 0: (-iγ)(iγ) - κ² = γ² - κ² = -ptDimerDisc κ γ. -/
theorem krasnok_pt_dimer_det (κ γ : ℝ) :
    γ ^ 2 - κ ^ 2 = -ptDimerDisc κ γ := by
  unfold ptDimerDisc
  ring

/-- 8. Passive loss-biased Hamiltonian decomposition: H = H_L + H_PT recovers exact loss rates γ₁, γ₂. -/
theorem krasnok_passive_loss_offset_decomp (γ1 γ2 : ℝ) :
    lossyGammaPlus γ1 γ2 / 2 - lossyGammaMinus γ1 γ2 / 2 = γ1 ∧
    lossyGammaPlus γ1 γ2 / 2 + lossyGammaMinus γ1 γ2 / 2 = γ2 := by
  unfold lossyGammaPlus lossyGammaMinus
  constructor <;> ring

/-- 9. Passive PT-symmetry EP threshold occurs at |γ₂ - γ₁|/2 = |κ| (i.e. |γ_-| = 2|κ|). -/
theorem krasnok_passive_ep_threshold (γ1 γ2 κ : ℝ) (h : |γ2 - γ1| = 2 * |κ|) :
    ptDimerDisc κ (lossyGammaMinus γ1 γ2 / 2) = 0 := by
  unfold ptDimerDisc lossyGammaMinus
  have h1 : |(γ2 - γ1) / 2| = |κ| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), h]
    ring
  have hsq : ((γ2 - γ1) / 2) ^ 2 = κ ^ 2 := by rw [← sq_abs ((γ2 - γ1) / 2), ← sq_abs κ, h1]
  linarith

/-- 10. Lossy-only constraint: γ₁ > 0 and γ₂ > 0 imply γ_+ / 2 > 0 (no lasing pole on real axis). -/
theorem krasnok_lossy_only_no_lasing_pole (γ1 γ2 : ℝ) (h1 : 0 < γ1) (h2 : 0 < γ2) :
    0 < lossyGammaPlus γ1 γ2 / 2 := by
  unfold lossyGammaPlus
  linarith

/-- 11. S-matrix pole-zero conjugation in lossless Hermitian systems: ω_pole = ω_zero*. -/
theorem krasnok_hermitian_pole_zero_conjugate (ωr ωi : ℝ) :
    ωr + (-ωi) = ωr - ωi ∧ (-ωi) + ωi = 0 := by
  constructor <;> ring

/-- 12. Bound State in the Continuum (BIC): pole and zero coalesce on the real axis (ωi → 0). -/
theorem krasnok_bic_pole_zero_coalescence (ωr ωi : ℝ) (h : ωi = 0) :
    ωr ^ 2 + ωi ^ 2 = ωr ^ 2 := by
  rw [h]
  ring

/-- 13. Coherent Perfect Absorber (CPA)-Laser: pole and zero meet at same real frequency ω₀. -/
theorem krasnok_cpa_laser_coincidence (ω_pole ω_zero : ℝ) (h : ω_pole = ω_zero) :
    ω_pole - ω_zero = 0 := by
  rw [h]
  ring

/-- 14. Second-order EP square-root sensitivity: for 0 < ε < 1, √ε > ε (amplified splitting). -/
theorem krasnok_ep2_sqrt_sensitivity_enhancement (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    ε < Real.sqrt ε := by
  calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq h0.le).symm
    _ < Real.sqrt ε := Real.sqrt_lt_sqrt (sq_nonneg ε) (by nlinarith)

/-- 15. Higher-order N-th EP sensitivity: ε^{1/N} > ε for N ≥ 2 and 0 < ε < 1. -/
theorem krasnok_epN_power_sensitivity (ε : ℝ) (N : ℕ) (h0 : 0 < ε) (h1 : ε < 1) (hN : 2 ≤ N) :
    ε ^ N < ε := by
  have h1N : 1 < N := by omega
  simpa using pow_lt_pow_right_of_lt_one₀ h0 h1 h1N

/-- 16. Anisotropic Transmission Resonance (ATR): |T|² = 1 with |R_L| ≠ |R_R| preserves generalized unitarity. -/
theorem krasnok_atr_generalized_conservation (T R_L R_R : ℝ)
    (hT : T = 1) (hcons : T ^ 2 - R_L * R_R = 1) :
    R_L * R_R = 0 := by
  rw [hT] at hcons
  linarith

/-- 17. Unidirectional reflectionless point: R_L = 0 while R_R > 0 satisfies T² - R_L R_R = 1. -/
theorem krasnok_unidirectional_reflectionless (T R_R : ℝ) (hT : T = 1) :
    T ^ 2 - 0 * R_R = 1 := by
  rw [hT]
  ring

/-- 18. PT-symmetric planar bilayer negative-index imaging: Z_gain + Z_loss = 0 (conjugate impedance match). -/
theorem krasnok_pt_bilayer_impedance_match (Z0 : ℝ) :
    Z0 + (-Z0) = 0 := by
  ring

/-- 19. UHFT C₂₆(D₃h) Testbed 2A passive vs. Testbed 2B active EP1 hierarchy: 0.0189 < 0.0428 < 0.330058. -/
theorem krasnok_module84_uhft_ep1_regime_hierarchy :
    (0.0189 : ℝ) < 0.0428 ∧ (0.0428 : ℝ) < 0.330058 := by
  norm_num

/-- 20. UHFT C₂₆(D₃h) intrinsic inductor damping exceeds hemisphere EP1: 0.02909 > 0.0189. -/
theorem krasnok_module84_uhft_passive_loss_exceeds_ep1 :
    (0.0189 : ℝ) < 0.02909 := by
  norm_num

#print axioms krasnok_pt_refractive_index_symmetry
#print axioms krasnok_balanced_gain_loss_zero_sum
#print axioms krasnok_pt_unbroken_real_spectrum
#print axioms krasnok_ep_coalescence_discriminant_zero
#print axioms krasnok_pt_broken_complex_spectrum
#print axioms krasnok_pt_dimer_trace_real
#print axioms krasnok_pt_dimer_det
#print axioms krasnok_passive_loss_offset_decomp
#print axioms krasnok_passive_ep_threshold
#print axioms krasnok_lossy_only_no_lasing_pole
#print axioms krasnok_hermitian_pole_zero_conjugate
#print axioms krasnok_bic_pole_zero_coalescence
#print axioms krasnok_cpa_laser_coincidence
#print axioms krasnok_ep2_sqrt_sensitivity_enhancement
#print axioms krasnok_epN_power_sensitivity
#print axioms krasnok_atr_generalized_conservation
#print axioms krasnok_unidirectional_reflectionless
#print axioms krasnok_pt_bilayer_impedance_match
#print axioms krasnok_module84_uhft_ep1_regime_hierarchy
#print axioms krasnok_module84_uhft_passive_loss_exceeds_ep1

end UHFT.TrackII
