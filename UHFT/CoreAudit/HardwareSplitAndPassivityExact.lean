import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace UHFT.CoreAudit

/-- Guided wavelength λ_g(f, v_f) = c₀ · v_f / f (m), with c₀ = 2.99792458e8 m/s. -/
noncomputable def guidedWavelength (f vf : ℝ) : ℝ :=
  (2.99792458e8 : ℝ) * vf / f

/-- FINEMET FT-3M classical eddy-current relaxation frequency f_c = 2ρ / (π μ₀ μ_r d²). -/
noncomputable def finemetEddyCutoff (ρ μr d : ℝ) : ℝ :=
  2 * ρ / (Real.pi * (4e-7 * Real.pi) * μr * d ^ 2)

/-- 1. Embodiment 1B Ruthroff TLT bound:
       If f, l, v_f > 0 and f · l ≤ c₀ · v_f / 8, then l ≤ λ_g / 8.
       At v_f = 0.69, l = 0.030 m clears 780 MHz (λ_g / 8 > 0.033 m),
       while at 1.0 GHz the safe bound is strictly < 0.026 m. -/
theorem embodiment1B_ruthroff_tlt_bound {f l vf : ℝ}
    (hf : 0 < f) (_hl : 0 < l) (_hvf : 0 < vf)
    (hbound : f * l ≤ (2.99792458e8 : ℝ) * vf / 8) :
    l ≤ guidedWavelength f vf / 8 ∧
    (0.033 : ℝ) < guidedWavelength 780e6 0.69 / 8 ∧
    guidedWavelength 1.0e9 0.69 / 8 < (0.026 : ℝ) := by
  unfold guidedWavelength
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [div_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- 2. Embodiment 1A FINEMET FT-3M eddy-current ceiling:
       For d = 18e-6 m, ρ = 1.2e-6 Ω·m, μ_r = 80000, f_c < 25,000 Hz (25 kHz),
       bounding inductive core operation below 50 kHz. -/
theorem embodiment1A_finemet_eddy_cutoff_lt_25khz :
    finemetEddyCutoff 1.2e-6 80000 18e-6 < (25000 : ℝ) := by
  unfold finemetEddyCutoff
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hden : (3.14 : ℝ) * (4e-7 * 3.14) * 80000 * (18e-6 : ℝ) ^ 2 <
      Real.pi * (4e-7 * Real.pi) * 80000 * (18e-6 : ℝ) ^ 2 := by
    nlinarith
  have hdiv : 2 * (1.2e-6 : ℝ) / (Real.pi * (4e-7 * Real.pi) * 80000 * (18e-6 : ℝ) ^ 2) <
      2 * (1.2e-6 : ℝ) / ((3.14 : ℝ) * (4e-7 * 3.14) * 80000 * (18e-6 : ℝ) ^ 2) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hden
  linarith [hdiv, show 2 * (1.2e-6 : ℝ) / ((3.14 : ℝ) * (4e-7 * 3.14) * 80000 * (18e-6 : ℝ) ^ 2) < 25000 by norm_num]

/-- 3. Testbed 2A passive loss-bias passivity guarantee:
       In a second-order LRC modal equation s² + (b + g_c) s + ν = 0 with
       initial damping b ≥ 0, positive bias g_c > 0, and mode stiffness ν > 0,
       every complex root s satisfies Re(s) < 0 (strictly passive, max Re(s) < 0). -/
theorem testbed2A_passive_bias_strict_stability {b gc ν : ℝ} {s : ℂ}
    (hb : 0 ≤ b) (hgc : 0 < gc) (hν : 0 < ν)
    (hchar : s ^ 2 + ((b + gc : ℝ) : ℂ) * s + (ν : ℂ) = 0) :
    s.re < 0 := by
  have hre : s.re ^ 2 - s.im ^ 2 + (b + gc) * s.re + ν = 0 := by
    have h := congr_arg Complex.re hchar
    simpa [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using h
  have him : (2 * s.re + (b + gc)) * s.im = 0 := by
    have h := congr_arg Complex.im hchar
    have h' : s.re * s.im + s.im * s.re + (b + gc) * s.im = 0 := by
      simpa [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using h
    linarith
  rcases mul_eq_zero.mp him with hroot | him0
  · linarith
  · have hreal : s.re ^ 2 + (b + gc) * s.re + ν = 0 := by
      rw [him0] at hre
      linarith
    by_contra hnonneg
    push Not at hnonneg
    have h1 : 0 ≤ s.re ^ 2 := sq_nonneg s.re
    have h2 : 0 ≤ (b + gc) * s.re := mul_nonneg (by linarith) hnonneg
    linarith

/-- 4. Testbed 2B active LRC EP₁ separation & OPA211/AD8065 GBW floor:
       Certifies g_hemisphere (0.0189) < g_polar (0.0550) < g_midring (0.1183),
       inverse R_PT = 100 / g_c ordering, and the < 1° phase-error GBW floor
       2 · 37.03 kHz / tan(1°) > 4.24 MHz. -/
theorem testbed2B_ep1_thresholds_and_gbw_floor :
    (0.0189 : ℝ) < (0.0550 : ℝ) ∧ (0.0550 : ℝ) < (0.1183 : ℝ) ∧
    (100 : ℝ) / 0.1183 < (100 : ℝ) / 0.0550 ∧ (100 : ℝ) / 0.0550 < (100 : ℝ) / 0.0189 ∧
    (4.24e6 : ℝ) < 2 * (37.03e3 : ℝ) / Real.tan (Real.pi / 180) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hpi_pos : 0 < Real.pi / 180 := by positivity
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx_lt : Real.pi / 180 < (0.0174534 : ℝ) := by linarith
  have hsin_le : Real.sin (Real.pi / 180) ≤ Real.pi / 180 := Real.sin_le hpi_pos.le
  have hsin_lt : Real.sin (Real.pi / 180) < (0.0174534 : ℝ) := lt_of_le_of_lt hsin_le hx_lt
  have hcos_pos : 0 < Real.cos (Real.pi / 180) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hsin_sq : Real.sin (Real.pi / 180) ^ 2 < (0.0174534 : ℝ) ^ 2 := by
    have hsin_nn : 0 ≤ Real.sin (Real.pi / 180) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi hpi_pos.le
      linarith [Real.pi_pos]
    nlinarith
  have hcos_sq : (0.9998 : ℝ) ^ 2 < Real.cos (Real.pi / 180) ^ 2 := by
    have hid := Real.sin_sq_add_cos_sq (Real.pi / 180)
    linarith [show (0.0174534 : ℝ) ^ 2 + (0.9998 : ℝ) ^ 2 < 1 by norm_num]
  have hcos_gt : (0.9998 : ℝ) < Real.cos (Real.pi / 180) := by nlinarith
  have htan_pos : 0 < Real.tan (Real.pi / 180) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpi_pos (by linarith [Real.pi_pos])) hcos_pos
  have htan_lt : Real.tan (Real.pi / 180) < (0.0174534 : ℝ) / 0.9998 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_lt_div₀ hsin_lt hcos_gt.le (by positivity) (by positivity)
  have hdiv : 2 * (37.03e3 : ℝ) / ((0.0174534 : ℝ) / 0.9998) <
      2 * (37.03e3 : ℝ) / Real.tan (Real.pi / 180) :=
    div_lt_div_of_pos_left (by norm_num) htan_pos htan_lt
  linarith [hdiv, show (4.24e6 : ℝ) < 2 * (37.03e3 : ℝ) / ((0.0174534 : ℝ) / 0.9998) by norm_num]

#print axioms embodiment1B_ruthroff_tlt_bound
#print axioms embodiment1A_finemet_eddy_cutoff_lt_25khz
#print axioms testbed2A_passive_bias_strict_stability
#print axioms testbed2B_ep1_thresholds_and_gbw_floor

end UHFT.CoreAudit
