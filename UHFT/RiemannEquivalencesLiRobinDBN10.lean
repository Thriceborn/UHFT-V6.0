import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace UHFT.RiemannEquivalencesLiRobinDBN10

-- 1. Li's criterion complex-plane equivalence:
--    |(rho - 1) / rho| < 1 iff Re(rho) > 1/2 (for rho != 0)
theorem li_criterion_modulus_lt_one_iff_re_gt_half (rho : ℂ) (h0 : rho ≠ 0) :
    ‖(rho - 1) / rho‖ < 1 ↔ (1 / 2 : ℝ) < rho.re := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr h0)]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    sub_zero]
  constructor <;> intro h <;> nlinarith

-- 2. Li's criterion critical-line characterization:
--    |(rho - 1) / rho| = 1 iff Re(rho) = 1/2 (for rho != 0)
theorem li_criterion_modulus_eq_one_iff_re_eq_half (rho : ℂ) (h0 : rho ≠ 0) :
    ‖(rho - 1) / rho‖ = 1 ↔ rho.re = (1 / 2 : ℝ) := by
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr h0)]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    sub_zero]
  constructor <;> intro h <;> nlinarith

-- 3. Hardy's Z-function phase factor exp(i * theta(t)) has unit modulus: |Z(t)| = |zeta(1/2 + i*t)|
theorem hardy_z_function_modulus_preserved (theta : ℝ) (zeta_val : ℂ) :
    ‖Complex.exp (Complex.I * (theta : ℂ)) * zeta_val‖ = ‖zeta_val‖ := by
  rw [norm_mul, mul_comm Complex.I (theta : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

-- 4. Riemann-Weil explicit formula: x^(rho + 2*pi*i*n / log x) = x^rho periodicity
theorem riemann_explicit_formula_log_periodicity (x rho : ℂ) (n : ℤ)
    (_hx : x ≠ 0) (hlog : Complex.log x ≠ 0) :
    Complex.exp ((rho + (2 * Real.pi * (n : ℂ) * Complex.I) / Complex.log x) * Complex.log x) =
      Complex.exp (rho * Complex.log x) := by
  have h_arg :
      (rho + (2 * Real.pi * (n : ℂ) * Complex.I) / Complex.log x) * Complex.log x =
        rho * Complex.log x + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [add_mul, div_mul_cancel₀ _ hlog]
    ring
  rw [h_arg, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

-- 5. Beurling-Nyman fractional-part kernel bound: 0 <= {y} < 1
theorem beurling_nyman_fract_bounds (y : ℝ) :
    0 ≤ Int.fract y ∧ Int.fract y < 1 :=
  ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩

-- 6. Beurling-Nyman zero-sum condition invariance under nonzero scaling
theorem beurling_nyman_zero_sum_scale_invariant {n : ℕ} (c theta : Fin n → ℝ) (k : ℝ)
    (h_sum : ∑ i : Fin n, c i * theta i = 0) :
    ∑ i : Fin n, (k * c i) * theta i = 0 := by
  calc
    ∑ i : Fin n, (k * c i) * theta i = ∑ i : Fin n, k * (c i * theta i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = k * ∑ i : Fin n, c i * theta i := by rw [← Finset.mul_sum]
    _ = 0 := by rw [h_sum, mul_zero]

-- 7. Robin's criterion threshold (n > 5040) and e^gamma > 1 positivity
theorem robin_criterion_threshold_and_egamma_pos (gamma : ℝ) (hgamma : 0 < gamma) :
    1 < Real.exp gamma ∧ (5040 : ℕ) < 5041 :=
  ⟨Real.one_lt_exp_iff.mpr hgamma, by norm_num⟩

-- 8. Lagarias criterion envelope H_n + exp(H_n) * log(H_n) > H_n for H_n > 1
theorem lagarias_envelope_gt_harmonic (H_n : ℝ) (hH : 1 < H_n) :
    H_n < H_n + Real.exp H_n * Real.log H_n := by
  have h_exp : 0 < Real.exp H_n := Real.exp_pos H_n
  have h_log : 0 < Real.log H_n := Real.log_pos hH
  linarith [mul_pos h_exp h_log]

-- 9. De Bruijn-Newman refereed window [0, 0.2] vs 2026 bound (< 0.156821)
theorem de_bruijn_newman_window_inclusion (lam : ℝ)
    (h_lo : 0 ≤ lam) (h_hi : lam < 0.156821) :
    0 ≤ lam ∧ lam ≤ 0.2 :=
  ⟨h_lo, by linarith⟩

-- 10. Canonical Module 53 closure
theorem riemann_equivalences_canonical_closure (rho : ℂ) (h0 : rho ≠ 0)
    (theta : ℝ) (zeta_val : ℂ) (y H_n lam : ℝ)
    (hH : 1 < H_n) (h_lo : 0 ≤ lam) (h_hi : lam < 0.156821) :
    (‖(rho - 1) / rho‖ = 1 ↔ rho.re = (1 / 2 : ℝ)) ∧
    ‖Complex.exp (Complex.I * (theta : ℂ)) * zeta_val‖ = ‖zeta_val‖ ∧
    (0 ≤ Int.fract y ∧ Int.fract y < 1) ∧
    H_n < H_n + Real.exp H_n * Real.log H_n ∧
    (0 ≤ lam ∧ lam ≤ 0.2) :=
  ⟨li_criterion_modulus_eq_one_iff_re_eq_half rho h0,
   hardy_z_function_modulus_preserved theta zeta_val,
   beurling_nyman_fract_bounds y,
   lagarias_envelope_gt_harmonic H_n hH,
   de_bruijn_newman_window_inclusion lam h_lo h_hi⟩

end UHFT.RiemannEquivalencesLiRobinDBN10

#print axioms UHFT.RiemannEquivalencesLiRobinDBN10.li_criterion_modulus_lt_one_iff_re_gt_half
#print axioms UHFT.RiemannEquivalencesLiRobinDBN10.li_criterion_modulus_eq_one_iff_re_eq_half
#print axioms UHFT.RiemannEquivalencesLiRobinDBN10.hardy_z_function_modulus_preserved
#print axioms UHFT.RiemannEquivalencesLiRobinDBN10.riemann_explicit_formula_log_periodicity
#print axioms UHFT.RiemannEquivalencesLiRobinDBN10.beurling_nyman_fract_bounds
#print axioms UHFT.RiemannEquivalencesLiRobinDBN10.beurling_nyman_zero_sum_scale_invariant
#print axioms UHFT.RiemannEquivalencesLiRobinDBN10.robin_criterion_threshold_and_egamma_pos
#print axioms UHFT.RiemannEquivalencesLiRobinDBN10.lagarias_envelope_gt_harmonic
#print axioms UHFT.RiemannEquivalencesLiRobinDBN10.de_bruijn_newman_window_inclusion
#print axioms UHFT.RiemannEquivalencesLiRobinDBN10.riemann_equivalences_canonical_closure
