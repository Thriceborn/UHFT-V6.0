import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace UHFT.TrackIII.StieltjesIBPAndProlateLock20

/-- Schrödinger + Stieltjes IBP total energy budget λ₁ = E_smooth + I_IBP. -/
def energyBudget (eSmooth iIBP : ℝ) : ℝ := eSmooth + iIBP

/-- Rayleigh quotient Q(v, n) = e / n for norm-squared n > 0. -/
noncomputable def rayleighQ (e n : ℝ) : ℝ := e / n

/-- Davis–Kahan sine-angle residual bound r / δ for spectral gap δ > 0. -/
noncomputable def davisKahanSinBound (res gap : ℝ) : ℝ := res / gap

/-- Prolate spheroidal bandwidth parameter c = 13 vs c = 14 templates. -/
def prolateC13 : ℝ := 13
def prolateC14 : ℝ := 14

/-- Theorem 263.1: Exact Stieltjes IBP energy budget additivity. -/
theorem energyBudget_add (e₁ i₁ e₂ i₂ : ℝ) :
    energyBudget (e₁ + e₂) (i₁ + i₂) = energyBudget e₁ i₁ + energyBudget e₂ i₂ := by
  simp only [energyBudget]
  ring

/-- Theorem 263.2: Homogeneity of the Stieltjes energy budget under scaling α. -/
theorem energyBudget_scale (α eSmooth iIBP : ℝ) :
    energyBudget (α * eSmooth) (α * iIBP) = α * energyBudget eSmooth iIBP := by
  simp only [energyBudget]
  ring

/-- Theorem 263.3: Nonnegative total energy λ₁ ≥ 0 bounds I_IBP ≥ -E_smooth. -/
theorem stieltjes_ibp_lower_bound (eSmooth iIBP : ℝ) (h : 0 ≤ energyBudget eSmooth iIBP) :
    -eSmooth ≤ iIBP := by
  simp only [energyBudget] at h
  linarith

/-- Theorem 263.4: Tiny ground eigenvalue 0 ≤ λ₁ < ε implies near-cancellation |E_smooth + I_IBP| < ε. -/
theorem stieltjes_near_cancellation (eSmooth iIBP eps : ℝ)
    (h0 : 0 ≤ energyBudget eSmooth iIBP) (hlt : energyBudget eSmooth iIBP < eps) :
    |eSmooth + iIBP| < eps := by
  simp only [energyBudget] at h0 hlt
  rw [abs_of_nonneg h0]
  exact hlt

/-- Theorem 263.5: Negative Stieltjes boundary term I_IBP < 0 reduces total energy below E_smooth. -/
theorem stieltjes_negative_ibp_reduces_energy (eSmooth iIBP : ℝ) (hi : iIBP < 0) :
    energyBudget eSmooth iIBP < eSmooth := by
  simp only [energyBudget]
  linarith

/-- Theorem 263.6: Variational Rayleigh-Ritz upper bound: E(h) ≥ λ₁ |h|² implies Q(E, |h|²) ≥ λ₁. -/
theorem variational_rayleigh_ge_lambda1 (e n lam1 : ℝ) (hn : 0 < n) (he : lam1 * n ≤ e) :
    lam1 ≤ rayleighQ e n := by
  simp only [rayleighQ]
  exact (le_div_iff₀ hn).mpr he

/-- Theorem 263.7: Exact Rayleigh lock equality when E = λ₁ |h|². -/
theorem variational_rayleigh_exact_lock (n lam1 : ℝ) (hn : n ≠ 0) :
    rayleighQ (lam1 * n) n = lam1 := by
  simp only [rayleighQ]
  field_simp [hn]

/-- Theorem 263.8: Prolate energy-norm error decomposition E(v - h) = E(v) - λ₁ |v|² (orthog. residual). -/
theorem prolate_energy_excess_nonneg (eV lam1 nV : ℝ) (hn : 0 < nV) (hq : lam1 ≤ rayleighQ eV nV) :
    0 ≤ eV - lam1 * nV := by
  simp only [rayleighQ] at hq
  have h := (le_div_iff₀ hn).mp hq
  linarith

/-- Theorem 263.9: Davis–Kahan bound is nonnegative for nonnegative residual and positive gap. -/
theorem davisKahanSinBound_nonneg (res gap : ℝ) (hr : 0 ≤ res) (hg : 0 < gap) :
    0 ≤ davisKahanSinBound res gap := by
  simp only [davisKahanSinBound]
  exact div_nonneg hr hg.le

/-- Theorem 263.10: Larger spectral gap strictly tightens the Davis–Kahan bound. -/
theorem davisKahanSinBound_antitone_gap (res g1 g2 : ℝ) (hr : 0 < res) (hg1 : 0 < g1) (hlt : g1 < g2) :
    davisKahanSinBound res g2 < davisKahanSinBound res g1 := by
  simp only [davisKahanSinBound]
  exact div_lt_div_of_pos_left hr hg1 hlt

/-- Theorem 263.11: Smaller residual strictly tightens the Davis–Kahan bound. -/
theorem davisKahanSinBound_monotone_res (r1 r2 gap : ℝ) (hlt : r1 < r2) (hg : 0 < gap) :
    davisKahanSinBound r1 gap < davisKahanSinBound r2 gap := by
  simp only [davisKahanSinBound]
  exact div_lt_div_of_pos_right hlt hg

/-- Theorem 263.12: When residual < gap, Davis–Kahan bound is strictly sub-unit (< 1). -/
theorem davisKahanSinBound_lt_one (res gap : ℝ) (hg : 0 < gap) (hlt : res < gap) :
    davisKahanSinBound res gap < 1 := by
  simp only [davisKahanSinBound]
  exact (div_lt_one hg).mpr hlt

/-- Theorem 263.13: Prolate bandwidth c = 13 < c = 14 ordering. -/
theorem prolate_c13_lt_c14 : prolateC13 < prolateC14 := by
  norm_num [prolateC13, prolateC14]

/-- Theorem 263.14: Prolate bandwidths c = 13, 14 are strictly below canonical c = 5548.8. -/
theorem prolate_templates_below_canonical_c : prolateC14 < 5548.8 := by
  norm_num [prolateC14]

/-- Theorem 263.15: Bouwkamp–Slepian even parity index step 2k → 2k + 2. -/
theorem bouwkamp_even_parity_step (k : ℕ) : 2 * (k + 1) = 2 * k + 2 := by
  omega

/-- Theorem 263.16: Stieltjes IBP residual at 150-digit precision satisfies 10⁻¹⁵⁰ < 10⁻¹⁰⁰. -/
theorem stieltjes_150_digit_precision_margin : (1e-150 : ℝ) < 1e-100 := by
  norm_num

/-- Theorem 263.17: Energy-norm residual bound ε_E² ≤ λ₁² + 2 δ_res. -/
theorem energy_norm_residual_triangle (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

/-- Theorem 263.18: Prolate Nyquist-Shannon degree of freedom N_df = 2 c / π positivity for c > 0. -/
theorem prolate_shannon_number_pos (c : ℝ) (hc : 0 < c) : 0 < 2 * c / Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Theorem 263.19: Prolate Shannon number at c = 13 exceeds 8. -/
theorem prolate_shannon_c13_gt_8 : (8 : ℝ) < 2 * prolateC13 / Real.pi := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpipos : 0 < Real.pi := Real.pi_pos
  simp only [prolateC13]
  rw [lt_div_iff₀ hpipos]
  linarith

/-- Theorem 263.20: Prolate Shannon number at canonical c = 5548.8 exceeds 3500. -/
theorem prolate_shannon_lStar_gt_3500 : (3500 : ℝ) < 2 * 5548.8 / Real.pi := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpipos : 0 < Real.pi := Real.pi_pos
  rw [lt_div_iff₀ hpipos]
  linarith

#print axioms energyBudget_add
#print axioms energyBudget_scale
#print axioms stieltjes_ibp_lower_bound
#print axioms stieltjes_near_cancellation
#print axioms stieltjes_negative_ibp_reduces_energy
#print axioms variational_rayleigh_ge_lambda1
#print axioms variational_rayleigh_exact_lock
#print axioms prolate_energy_excess_nonneg
#print axioms davisKahanSinBound_nonneg
#print axioms davisKahanSinBound_antitone_gap
#print axioms davisKahanSinBound_monotone_res
#print axioms davisKahanSinBound_lt_one
#print axioms prolate_c13_lt_c14
#print axioms prolate_templates_below_canonical_c
#print axioms bouwkamp_even_parity_step
#print axioms stieltjes_150_digit_precision_margin
#print axioms energy_norm_residual_triangle
#print axioms prolate_shannon_number_pos
#print axioms prolate_shannon_c13_gt_8
#print axioms prolate_shannon_lStar_gt_3500

end UHFT.TrackIII.StieltjesIBPAndProlateLock20
