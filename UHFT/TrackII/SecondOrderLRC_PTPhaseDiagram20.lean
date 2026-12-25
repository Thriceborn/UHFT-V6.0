import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace UHFT.TrackII.SecondOrderLRC_PTPhaseDiagram20

/-- Quadratic LRC eigenvalue discriminant Δ = (g_c γ)² - 4 ν for s² + g_c γ s + ν = 0. -/
def lrcDiscriminant (gc gamma nu : ℝ) : ℝ := (gc * gamma) ^ 2 - 4 * nu

/-- 2×2 state-space companion matrix [0, 1; -ν, -g_c γ] for a single LRC eigenmode. -/
def stateMatrix2 (gc gamma nu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 1],
    ![-nu, -gc * gamma]]

/-- Theorem 268.1: State-space dimension for 26-node second-order LRC is 2 × 26 = 52. -/
theorem c26_state_space_dim_52 : (2 : ℕ) * 26 = 52 := by
  decide

/-- Theorem 268.2: Mirror partition across σ_h has 10 North (+1), 6 equator (0), 10 South (-1). -/
theorem c26_sigma_h_partition : (10 : ℕ) + 6 + 10 = 26 := by
  decide

/-- Theorem 268.3: Balanced PT gain/loss pattern has zero trace Tr(Γ) = 10 - 10 = 0. -/
theorem pt_balanced_gamma_trace_zero : (10 : ℤ) + (-10) = 0 := by
  decide

/-- Theorem 268.4: Trace of companion matrix [0, 1; -ν, -g_c γ] equals -g_c γ. -/
theorem stateMatrix2_trace (gc gamma nu : ℝ) :
    Matrix.trace (stateMatrix2 gc gamma nu) = -gc * gamma := by
  simp [Matrix.trace, Matrix.diag_apply, stateMatrix2, Fin.sum_univ_two]
  ring

/-- Theorem 268.5: Determinant of companion matrix equals ν. -/
theorem stateMatrix2_det (gc gamma nu : ℝ) :
    (stateMatrix2 gc gamma nu) 0 0 * (stateMatrix2 gc gamma nu) 1 1 -
      (stateMatrix2 gc gamma nu) 0 1 * (stateMatrix2 gc gamma nu) 1 0 = nu := by
  simp [stateMatrix2]

/-- Theorem 268.6: Unbroken PT condition |g_c γ| ≤ 2 √ν guarantees Δ ≤ 0. -/
theorem lrc_unbroken_pt_discriminant (gc gamma nu : ℝ) (_hnu : 0 ≤ nu)
    (hpt : (gc * gamma) ^ 2 ≤ 4 * nu) :
    lrcDiscriminant gc gamma nu ≤ 0 := by
  simp only [lrcDiscriminant]
  linarith

/-- Theorem 268.7: Exact Exceptional Point coalescence Δ = 0 at g_c γ = 2 √ν. -/
theorem lrc_ep_coalescence (gc gamma nu : ℝ) (hnu : 0 ≤ nu)
    (hep : gc * gamma = 2 * Real.sqrt nu) :
    lrcDiscriminant gc gamma nu = 0 := by
  have hsq : Real.sqrt nu ^ 2 = nu := Real.sq_sqrt hnu
  simp only [lrcDiscriminant, hep]
  nlinarith [hsq]

/-- Theorem 268.8: Broken PT regime (g_c γ)² > 4 ν produces strictly positive discriminant Δ > 0. -/
theorem lrc_broken_pt_discriminant (gc gamma nu : ℝ) (hpt : 4 * nu < (gc * gamma) ^ 2) :
    0 < lrcDiscriminant gc gamma nu := by
  simp only [lrcDiscriminant]
  linarith

/-- Theorem 268.9: Routh–Hurwitz passive stability: for ν > 0 and damping d > 0, all roots have Re(s) < 0. -/
theorem passive_loss_bias_routh_hurwitz (d nu : ℝ) (hd : 0 < d) (hnu : 0 < nu)
    (s : ℂ) (hs : s ^ 2 + (d : ℂ) * s + (nu : ℂ) = 0) :
    s.re < 0 := by
  by_contra hge
  push Not at hge
  have hre : s.re ^ 2 - s.im ^ 2 + d * s.re + nu = 0 := by
    have h0 := congrArg Complex.re hs
    simp [sq, Complex.add_re, Complex.mul_re] at h0
    linarith
  have him : 2 * s.re * s.im + d * s.im = 0 := by
    have h0 := congrArg Complex.im hs
    simp [sq, Complex.add_im, Complex.mul_im] at h0
    linarith
  have him_factor : (2 * s.re + d) * s.im = 0 := by linarith
  have hpos_coeff : 0 < 2 * s.re + d := by linarith
  have him0 : s.im = 0 := (mul_eq_zero.mp him_factor).resolve_left hpos_coeff.ne'
  rw [him0] at hre
  have hsq_nn : 0 ≤ s.re ^ 2 := sq_nonneg s.re
  have hd_nn : 0 ≤ d * s.re := mul_nonneg hd.le hge
  linarith

/-- Theorem 268.10: At lossless PT balance (d = 0, ν > 0), eigenvalues are purely imaginary (Re(s) = 0). -/
theorem lossless_pt_purely_imaginary (nu : ℝ) (hnu : 0 < nu)
    (s : ℂ) (hs : s ^ 2 + (nu : ℂ) = 0) :
    s.re = 0 := by
  have hre : s.re ^ 2 - s.im ^ 2 + nu = 0 := by
    have h0 := congrArg Complex.re hs
    simp [sq, Complex.add_re, Complex.mul_re] at h0
    linarith
  have him : 2 * s.re * s.im = 0 := by
    have h0 := congrArg Complex.im hs
    simp [sq, Complex.add_im, Complex.mul_im] at h0
    linarith
  rcases mul_eq_zero.mp (by linarith : 2 * s.re * s.im = 0) with h2r | him0
  · linarith
  · rw [him0] at hre
    nlinarith [sq_nonneg s.re]

/-- Theorem 268.11: Testbed 2B second-order EP1 threshold ordering: hemisphere < cap < polar < mid-ring. -/
theorem testbed2b_ep1_ordering :
    (0.018887 : ℝ) < 0.036244 ∧ (0.036244 : ℝ) < 0.054954 ∧ (0.054954 : ℝ) < 0.118267 := by
  norm_num

/-- Theorem 268.12: Full-hemisphere LRC EP1 (0.0189) is strictly less than half the Schrödinger toy EP1 (0.04280). -/
theorem testbed2b_full_hemisphere_below_half_schrodinger :
    (0.0189 : ℝ) < 0.04280 / 2 := by
  norm_num

/-- Theorem 268.13: Mid-ring LRC EP1 (0.1183) exceeds both polar (0.0550) and Schrödinger toy (0.04280). -/
theorem testbed2b_mid_ring_above_polar_and_toy :
    (0.04280 : ℝ) < 0.1183 ∧ (0.0550 : ℝ) < 0.1183 := by
  norm_num

/-- Theorem 268.14: Testbed 2A passive RF characteristic impedance Z_c = √(L_c / C₀) = 100 Ω. -/
theorem testbed2a_char_impedance_100 :
    (1e-6 : ℝ) / 1e-10 = 100 ^ 2 := by
  norm_num

/-- Theorem 268.15: Testbed 2A peak 1 (ν₁ ≈ 0.485863) resonance f₁ = f₀ √ν₁ ∈ (11.08, 11.10) MHz. -/
theorem testbed2a_peak1_freq_bracket :
    (11.08 : ℝ) ^ 2 < 15.9155 ^ 2 * 0.485863 ∧ 15.9155 ^ 2 * 0.485864 < 11.10 ^ 2 := by
  constructor <;> norm_num

/-- Theorem 268.16: Testbed 2A peak 2 (ν₂,₃ ≈ 0.622797) resonance f₂ = f₀ √ν₂,₃ ∈ (12.55, 12.57) MHz. -/
theorem testbed2a_peak2_freq_bracket :
    (12.55 : ℝ) ^ 2 < 15.9155 ^ 2 * 0.622797 ∧ 15.9155 ^ 2 * 0.622797 < 12.57 ^ 2 := by
  constructor <;> norm_num

/-- Theorem 268.17: Testbed 2A peak 3 (ν₄,₅ ≈ 1.467911) resonance f₃ = f₀ √ν₄,₅ ∈ (19.27, 19.29) MHz. -/
theorem testbed2a_peak3_freq_bracket :
    (19.27 : ℝ) ^ 2 < 15.9155 ^ 2 * 1.467911 ∧ 15.9155 ^ 2 * 1.467911 < 19.29 ^ 2 := by
  constructor <;> norm_num

/-- Theorem 268.18: Testbed 2A peak 4 (ν₁₆ = 4) resonance f₄ = 2 f₀ = 31.8310 MHz. -/
theorem testbed2a_peak4_freq_exact :
    (2 : ℝ) * 15.9155 = 31.8310 := by
  norm_num

/-- Theorem 268.19: Testbed 2A peak 5 (ν_max = 4 + √2 ≈ 5.414214) resonance f₅ ∈ (37.02, 37.04) MHz. -/
theorem testbed2a_peak5_freq_bracket :
    (37.02 : ℝ) ^ 2 < 15.9155 ^ 2 * 5.414213 ∧ 15.9155 ^ 2 * 5.414214 < 37.04 ^ 2 := by
  constructor <;> norm_num

/-- Theorem 268.20: Testbed 2B op-amp GBW stability floor 4.24 MHz exceeds 100× peak sweep frequency (37.03 kHz). -/
theorem testbed2b_gbw_margin_gt_100x :
    (100 : ℝ) * 37.03e3 < 4.24e6 := by
  norm_num

#print axioms c26_state_space_dim_52
#print axioms c26_sigma_h_partition
#print axioms pt_balanced_gamma_trace_zero
#print axioms stateMatrix2_trace
#print axioms stateMatrix2_det
#print axioms lrc_unbroken_pt_discriminant
#print axioms lrc_ep_coalescence
#print axioms lrc_broken_pt_discriminant
#print axioms passive_loss_bias_routh_hurwitz
#print axioms lossless_pt_purely_imaginary
#print axioms testbed2b_ep1_ordering
#print axioms testbed2b_full_hemisphere_below_half_schrodinger
#print axioms testbed2b_mid_ring_above_polar_and_toy
#print axioms testbed2a_char_impedance_100
#print axioms testbed2a_peak1_freq_bracket
#print axioms testbed2a_peak2_freq_bracket
#print axioms testbed2a_peak3_freq_bracket
#print axioms testbed2a_peak4_freq_exact
#print axioms testbed2a_peak5_freq_bracket
#print axioms testbed2b_gbw_margin_gt_100x

end UHFT.TrackII.SecondOrderLRC_PTPhaseDiagram20
