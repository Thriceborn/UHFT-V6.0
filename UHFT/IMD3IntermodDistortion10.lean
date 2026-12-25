import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace UHFT.IMD3IntermodDistortion10

-- 1. EP1 Third-Order Intermodulation Distortion & Dynamic Range: exponential suppression scale exp(-alpha * x) is strictly positive and antitone
theorem imd3_exp_suppression_antitone (alpha x1 x2 : ℝ)
    (ha : 0 < alpha) (h12 : x1 ≤ x2) :
    0 < Real.exp (-alpha * x2) ∧ Real.exp (-alpha * x2) ≤ Real.exp (-alpha * x1) := by
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_le_exp.mpr
    nlinarith

-- 2. EP1 Third-Order Intermodulation Distortion & Dynamic Range: logarithmic scale composition log(u * v) = log u + log v and strict monotonicity
theorem imd3_log_scale_composition (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    Real.log (u * v) = Real.log u + Real.log v ∧ (u < v → Real.log u < Real.log v) := by
  constructor
  · exact Real.log_mul hu.ne' hv.ne'
  · intro huv
    exact Real.log_lt_log hu huv

-- 3. EP1 Third-Order Intermodulation Distortion & Dynamic Range: quadratic form discriminant bound (56 * x^2 + 8 * y^2 >= 0)
theorem imd3_quadratic_form_nonneg (x y : ℝ) :
    0 ≤ (56 : ℝ) * x ^ 2 + (8 : ℝ) * y ^ 2 := by
  positivity

-- 4. EP1 Third-Order Intermodulation Distortion & Dynamic Range: inverse-power attenuation 6 / r^8 is antitone in r > 0
theorem imd3_inverse_power_attenuation (r1 r2 : ℝ) (hr1 : 0 < r1) (h12 : r1 ≤ r2) :
    (6 : ℝ) / r2 ^ 8 ≤ (6 : ℝ) / r1 ^ 8 := by
  apply div_le_div_of_nonneg_left (by norm_num) (pow_pos hr1 8)
  exact pow_le_pow_left₀ hr1.le h12 8

-- 5. EP1 Third-Order Intermodulation Distortion & Dynamic Range: square-root spectral norm ordering sqrt(x + 12) > sqrt(x) for x >= 0
theorem imd3_sqrt_spectral_shift_gt (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt x < Real.sqrt (x + 12) := by
  apply Real.sqrt_lt_sqrt hx
  linarith

-- 6. EP1 Third-Order Intermodulation Distortion & Dynamic Range: normalized coupling p in [0, 1] satisfies 0 <= p * (1 - p) <= 1/4
theorem imd3_coupling_window_quarter_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ p * (1 - p) ∧ p * (1 - p) ≤ (1 / 4 : ℝ) := by
  constructor
  · exact mul_nonneg hp0 (sub_nonneg.mpr hp1)
  · nlinarith [sq_nonneg (p - 1 / 2)]

-- 7. EP1 Third-Order Intermodulation Distortion & Dynamic Range: finite mode-weighted spectral sum nonnegativity
theorem imd3_mode_weighted_sum_nonneg {m : ℕ} (w eig : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 ≤ eig i) :
    0 ≤ ∑ i : Fin m, w i * eig i := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (he i)

-- 8. EP1 Third-Order Intermodulation Distortion & Dynamic Range: complex phase-factor unitarity normSq(exp(i*theta) * z) = normSq(z)
theorem imd3_complex_phase_unitarity (theta : ℝ) (z : ℂ) :
    ‖Complex.exp (Complex.I * (theta : ℂ)) * z‖ = ‖z‖ := by
  rw [norm_mul, mul_comm Complex.I (theta : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

-- 9. EP1 Third-Order Intermodulation Distortion & Dynamic Range: discrete Z_6 symmetry residue scaling
theorem imd3_discrete_symmetry_residue (n q : ℤ) (hq : n = 6 * q) :
    n % 6 = 0 := by
  rw [hq]
  omega

-- 10. Canonical IMD3IntermodDistortion10 closure
theorem imd3_canonical_closure (alpha x1 x2 x y r1 r2 p theta : ℝ) (z : ℂ)
    (ha : 0 < alpha) (h12 : x1 ≤ x2) (hr1 : 0 < r1) (hr12 : r1 ≤ r2)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.exp (-alpha * x2) ≤ Real.exp (-alpha * x1) ∧
    0 ≤ (56 : ℝ) * x ^ 2 + (8 : ℝ) * y ^ 2 ∧
    (6 : ℝ) / r2 ^ 8 ≤ (6 : ℝ) / r1 ^ 8 ∧
    p * (1 - p) ≤ (1 / 4 : ℝ) ∧
    ‖Complex.exp (Complex.I * (theta : ℂ)) * z‖ = ‖z‖ := by
  exact ⟨(imd3_exp_suppression_antitone alpha x1 x2 ha h12).2,
         imd3_quadratic_form_nonneg x y,
         imd3_inverse_power_attenuation r1 r2 hr1 hr12,
         (imd3_coupling_window_quarter_bound p hp0 hp1).2,
         imd3_complex_phase_unitarity theta z⟩

end UHFT.IMD3IntermodDistortion10

#print axioms UHFT.IMD3IntermodDistortion10.imd3_exp_suppression_antitone
#print axioms UHFT.IMD3IntermodDistortion10.imd3_log_scale_composition
#print axioms UHFT.IMD3IntermodDistortion10.imd3_quadratic_form_nonneg
#print axioms UHFT.IMD3IntermodDistortion10.imd3_inverse_power_attenuation
#print axioms UHFT.IMD3IntermodDistortion10.imd3_sqrt_spectral_shift_gt
#print axioms UHFT.IMD3IntermodDistortion10.imd3_coupling_window_quarter_bound
#print axioms UHFT.IMD3IntermodDistortion10.imd3_mode_weighted_sum_nonneg
#print axioms UHFT.IMD3IntermodDistortion10.imd3_complex_phase_unitarity
#print axioms UHFT.IMD3IntermodDistortion10.imd3_discrete_symmetry_residue
#print axioms UHFT.IMD3IntermodDistortion10.imd3_canonical_closure
