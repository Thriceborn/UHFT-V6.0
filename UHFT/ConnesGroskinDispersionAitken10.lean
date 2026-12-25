import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# UHFT Module 51: Connes–Groskin Spectral Dispersion, Aitken Δ² & Prolate Leakage
Formalizes 10 theorems from `arXiv:2602.04022v1` and `arXiv:2605.20224v2`:
- Exact Aitken Δ² geometric recovery (`x_0 - d1^2 / (d2 - d1) = x_inf`)
- Groskin `c = 100` four-point `N`-sweep ratio over-determination
- Paley–Wiener proportionality refutation (`s(1600) != 4 * s(400)`)
- Step-size power-law dichotomy (`alpha > 1` finite tail vs `alpha <= 1`)
- Prolate zero-integral amplitude suppression `1/chi0 - 1/chi2`
- `Q^(1/2)` vs `L^2` bulk amplification comparison
- Sobolev–Galerkin rate `s(c) = 55 * log(c) - 128` monotonicity
- Groskin log-det linear invariant `-65.6 * c + 542` crossing & universality
-/

namespace UHFT.ConnesGroskinDispersionAitken10

-- 1. Exact Aitken-Delta^2 recovery on any geometric sequence x_k = x_inf + C * r^k
theorem aitken_delta2_exact_geometric_recovery (x_inf C r : ℝ)
    (hC : C ≠ 0) (hr1 : r ≠ 1) :
    let x0 := x_inf + C
    let x1 := x_inf + C * r
    let x2 := x_inf + C * r ^ 2
    let d1 := x1 - x0
    let d2 := x2 - x1
    x0 - d1 ^ 2 / (d2 - d1) = x_inf := by
  dsimp only
  have hden : (x_inf + C * r ^ 2 - (x_inf + C * r)) - (x_inf + C * r - (x_inf + C)) =
      C * (r - 1) ^ 2 := by ring
  have hne : C * (r - 1) ^ 2 ≠ 0 := mul_ne_zero hC (pow_ne_zero 2 (sub_ne_zero.mpr hr1))
  rw [hden]
  field_simp [hne]
  ring

-- 2. Groskin c = 100 four-point N-sweep ratio over-determination & monotone approach to -530.38
theorem aitken_c100_ratio_overdetermination :
    let x100 : ℝ := -190.92
    let x150 : ℝ := -247.19
    let x200 : ℝ := -294.31
    let x250 : ℝ := -333.68
    let d1 := x150 - x100
    let d2 := x200 - x150
    let d3 := x250 - x200
    let a1 := x100 - d1 ^ 2 / (d2 - d1)
    let a2 := x150 - d2 ^ 2 / (d3 - d2)
    (0.835 < |d2 / d1| ∧ |d2 / d1| < 0.838) ∧
    (0.835 < |d3 / d2| ∧ |d3 / d2| < 0.838) ∧
    |a2 - (-530.38)| < |a1 - (-530.38)| := by
  norm_num

-- 3. Paley-Wiener proportionality refutation (Groskin Sec. 8.2 / 11):
--    s(T) = sigma_eff * T / (2*pi) forces s(1600) = 4 * s(400), contradicting |s(1600) - s(400)| < 1
theorem paley_wiener_proportionality_refutation (sigma_eff pi_val : ℝ)
    (_hpi : pi_val ≠ 0)
    (h_s400 : 46.140 = sigma_eff * 400 / (2 * pi_val))
    (h_s1600 : 45.934 = sigma_eff * 1600 / (2 * pi_val)) :
    False := by
  have h4 : sigma_eff * 1600 / (2 * pi_val) = 4 * (sigma_eff * 400 / (2 * pi_val)) := by ring
  linarith

-- 4. Step-size power-law dichotomy: alpha > 1 gives positive finite tail C_step / ((alpha - 1) * c0^(alpha - 1)),
--    while alpha <= 1 gives p^(-alpha) >= p^(-1) for p >= 1
theorem step_size_alpha_gt_one_vs_le_one (C_step c0 alpha p : ℝ)
    (hC : 0 < C_step) (hc0 : 0 < c0) (hp : 1 ≤ p) :
    (1 < alpha → 0 < C_step / ((alpha - 1) * c0 ^ (alpha - 1))) ∧
    (alpha ≤ 1 → p ^ (-1 : ℝ) ≤ p ^ (-alpha)) := by
  constructor
  · intro ha
    have h_sub : 0 < alpha - 1 := by linarith
    have h_pow : 0 < c0 ^ (alpha - 1) := Real.rpow_pos_of_pos hc0 (alpha - 1)
    exact div_pos hC (mul_pos h_sub h_pow)
  · intro ha
    exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)

-- 5. Prolate zero-integral amplitude suppression: 1/chi0 - 1/chi2 = (chi2 - chi0)/(chi0 * chi2)
theorem prolate_zero_integral_h0_amplitude (chi0 chi2 : ℝ)
    (h0 : 0 < chi0) (h2 : 0 < chi2) (hle : chi2 ≤ chi0) (h0_le : chi0 ≤ 1) :
    1 / chi0 - 1 / chi2 = (chi2 - chi0) / (chi0 * chi2) ∧
    |1 / chi0 - 1 / chi2| ≤ (1 - chi2) / (chi0 * chi2) := by
  have h_eq : 1 / chi0 - 1 / chi2 = (chi2 - chi0) / (chi0 * chi2) := by
    field_simp [h0.ne', h2.ne']
  refine ⟨h_eq, ?_⟩
  rw [h_eq, abs_div, abs_of_pos (mul_pos h0 h2)]
  have h_nonpos : chi2 - chi0 ≤ 0 := by linarith
  rw [abs_of_nonpos h_nonpos]
  have h_num : -(chi2 - chi0) ≤ 1 - chi2 := by linarith
  exact div_le_div_of_nonneg_right h_num (mul_pos h0 h2).le

-- 6. Q^(1/2) energy-norm vs L^2 Davis-Kahan comparison when bulk coupling dominates L^2 residual
theorem q_half_vs_l2_bulk_amplification (lam1 lam2 E_tpl res_L2 : ℝ)
    (hgap : lam1 < lam2) (_h_tpl : lam1 ≤ E_tpl) (h_lt : E_tpl < lam2)
    (h_res : E_tpl - lam1 ≤ res_L2) (h_gap_le : lam2 - E_tpl ≤ lam2 - lam1) :
    (E_tpl - lam1) / (lam2 - lam1) ≤ res_L2 / (lam2 - E_tpl) := by
  have h1 : 0 < lam2 - lam1 := by linarith
  have h2 : 0 < lam2 - E_tpl := by linarith
  have h_res_nn : 0 ≤ res_L2 := by linarith
  calc
    (E_tpl - lam1) / (lam2 - lam1)
      ≤ res_L2 / (lam2 - lam1) := div_le_div_of_nonneg_right h_res h1.le
    _ ≤ res_L2 / (lam2 - E_tpl) := div_le_div_of_nonneg_left h_res_nn h2 h_gap_le

-- 7. Empirical Sobolev-Galerkin exponent s(c) = 55 * log(c) - 128 is strictly increasing
theorem sobolev_galerkin_rate_exponent_monotone (c1 c2 : ℝ)
    (hc1 : 0 < c1) (hc12 : c1 < c2) :
    55 * Real.log c1 - 128 < 55 * Real.log c2 - 128 := by
  have h_log : Real.log c1 < Real.log c2 := Real.log_lt_log hc1 hc12
  linarith

-- 8. Groskin bulk log-det linear invariant -65.6 * c + 542 is strictly antitone and crosses 0 in (8, 9)
theorem log_det_linear_invariant_antitone (c1 c2 : ℝ) (hc12 : c1 < c2) :
    -65.6 * c2 + 542 < -65.6 * c1 + 542 ∧
    0 < -65.6 * 8 + 542 ∧ -65.6 * 9 + 542 < 0 := by
  exact ⟨by linarith, by norm_num, by norm_num⟩

-- 9. Multi-zero universality: all rate ratios in [0.962, 1.000] stay within 3.8% of unity
theorem multi_zero_universality_rate_bounds (r : ℝ) (h_lo : 0.962 ≤ r) (h_hi : r ≤ 1.000) :
    |1 - r| ≤ 0.038 := by
  rw [abs_le]
  constructor <;> linarith

-- 10. Canonical Module 51 closure
theorem connes_groskin_dispersion_canonical_closure
    (x_inf C r chi0 chi2 c1 c2 : ℝ)
    (hC : C ≠ 0) (hr1 : r ≠ 1)
    (h0 : 0 < chi0) (h2 : 0 < chi2) (hle : chi2 ≤ chi0) (h0_le : chi0 ≤ 1)
    (hc1 : 0 < c1) (hc12 : c1 < c2) :
    (x_inf + C) - ((x_inf + C * r) - (x_inf + C)) ^ 2 /
      (((x_inf + C * r ^ 2) - (x_inf + C * r)) - ((x_inf + C * r) - (x_inf + C))) = x_inf ∧
    |1 / chi0 - 1 / chi2| ≤ (1 - chi2) / (chi0 * chi2) ∧
    55 * Real.log c1 - 128 < 55 * Real.log c2 - 128 := by
  refine ⟨aitken_delta2_exact_geometric_recovery x_inf C r hC hr1, ?_, ?_⟩
  · exact (prolate_zero_integral_h0_amplitude chi0 chi2 h0 h2 hle h0_le).2
  · exact sobolev_galerkin_rate_exponent_monotone c1 c2 hc1 hc12

end UHFT.ConnesGroskinDispersionAitken10

#print axioms UHFT.ConnesGroskinDispersionAitken10.aitken_delta2_exact_geometric_recovery
#print axioms UHFT.ConnesGroskinDispersionAitken10.aitken_c100_ratio_overdetermination
#print axioms UHFT.ConnesGroskinDispersionAitken10.paley_wiener_proportionality_refutation
#print axioms UHFT.ConnesGroskinDispersionAitken10.step_size_alpha_gt_one_vs_le_one
#print axioms UHFT.ConnesGroskinDispersionAitken10.prolate_zero_integral_h0_amplitude
#print axioms UHFT.ConnesGroskinDispersionAitken10.q_half_vs_l2_bulk_amplification
#print axioms UHFT.ConnesGroskinDispersionAitken10.sobolev_galerkin_rate_exponent_monotone
#print axioms UHFT.ConnesGroskinDispersionAitken10.log_det_linear_invariant_antitone
#print axioms UHFT.ConnesGroskinDispersionAitken10.multi_zero_universality_rate_bounds
#print axioms UHFT.ConnesGroskinDispersionAitken10.connes_groskin_dispersion_canonical_closure
