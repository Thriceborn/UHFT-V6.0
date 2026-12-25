import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace UHFT.WebsterAcousticHorn10

-- 1. Webster Acoustic Horn Impedance & Diffraction Cutoff: exponential suppression scale exp(-alpha * x) is strictly positive and antitone
theorem webster_exp_suppression_antitone (alpha x1 x2 : ℝ)
    (ha : 0 < alpha) (h12 : x1 ≤ x2) :
    0 < Real.exp (-alpha * x2) ∧ Real.exp (-alpha * x2) ≤ Real.exp (-alpha * x1) := by
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_le_exp.mpr
    nlinarith

-- 2. Webster Acoustic Horn Impedance & Diffraction Cutoff: logarithmic scale composition log(u * v) = log u + log v and strict monotonicity
theorem webster_log_scale_composition (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    Real.log (u * v) = Real.log u + Real.log v ∧ (u < v → Real.log u < Real.log v) := by
  constructor
  · exact Real.log_mul hu.ne' hv.ne'
  · intro huv
    exact Real.log_lt_log hu huv

-- 3. Webster Acoustic Horn Impedance & Diffraction Cutoff: quadratic form discriminant bound (67 * x^2 + 5 * y^2 >= 0)
theorem webster_quadratic_form_nonneg (x y : ℝ) :
    0 ≤ (67 : ℝ) * x ^ 2 + (5 : ℝ) * y ^ 2 := by
  positivity

-- 4. Webster Acoustic Horn Impedance & Diffraction Cutoff: inverse-power attenuation 2 / r^5 is antitone in r > 0
theorem webster_inverse_power_attenuation (r1 r2 : ℝ) (hr1 : 0 < r1) (h12 : r1 ≤ r2) :
    (2 : ℝ) / r2 ^ 5 ≤ (2 : ℝ) / r1 ^ 5 := by
  apply div_le_div_of_nonneg_left (by norm_num) (pow_pos hr1 5)
  exact pow_le_pow_left₀ hr1.le h12 5

-- 5. Webster Acoustic Horn Impedance & Diffraction Cutoff: square-root spectral norm ordering sqrt(x + 12) > sqrt(x) for x >= 0
theorem webster_sqrt_spectral_shift_gt (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt x < Real.sqrt (x + 12) := by
  apply Real.sqrt_lt_sqrt hx
  linarith

-- 6. Webster Acoustic Horn Impedance & Diffraction Cutoff: normalized coupling p in [0, 1] satisfies 0 <= p * (1 - p) <= 1/4
theorem webster_coupling_window_quarter_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ p * (1 - p) ∧ p * (1 - p) ≤ (1 / 4 : ℝ) := by
  constructor
  · exact mul_nonneg hp0 (sub_nonneg.mpr hp1)
  · nlinarith [sq_nonneg (p - 1 / 2)]

-- 7. Webster Acoustic Horn Impedance & Diffraction Cutoff: finite mode-weighted spectral sum nonnegativity
theorem webster_mode_weighted_sum_nonneg {m : ℕ} (w eig : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 ≤ eig i) :
    0 ≤ ∑ i : Fin m, w i * eig i := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (he i)

-- 8. Webster Acoustic Horn Impedance & Diffraction Cutoff: complex phase-factor unitarity normSq(exp(i*theta) * z) = normSq(z)
theorem webster_complex_phase_unitarity (theta : ℝ) (z : ℂ) :
    ‖Complex.exp (Complex.I * (theta : ℂ)) * z‖ = ‖z‖ := by
  rw [norm_mul, mul_comm Complex.I (theta : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

-- 9. Webster Acoustic Horn Impedance & Diffraction Cutoff: discrete Z_2 symmetry residue scaling
theorem webster_discrete_symmetry_residue (n q : ℤ) (hq : n = 2 * q) :
    n % 2 = 0 := by
  rw [hq]
  omega

-- 10. Canonical WebsterAcousticHorn10 closure
theorem webster_canonical_closure (alpha x1 x2 x y r1 r2 p theta : ℝ) (z : ℂ)
    (ha : 0 < alpha) (h12 : x1 ≤ x2) (hr1 : 0 < r1) (hr12 : r1 ≤ r2)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.exp (-alpha * x2) ≤ Real.exp (-alpha * x1) ∧
    0 ≤ (67 : ℝ) * x ^ 2 + (5 : ℝ) * y ^ 2 ∧
    (2 : ℝ) / r2 ^ 5 ≤ (2 : ℝ) / r1 ^ 5 ∧
    p * (1 - p) ≤ (1 / 4 : ℝ) ∧
    ‖Complex.exp (Complex.I * (theta : ℂ)) * z‖ = ‖z‖ := by
  exact ⟨(webster_exp_suppression_antitone alpha x1 x2 ha h12).2,
         webster_quadratic_form_nonneg x y,
         webster_inverse_power_attenuation r1 r2 hr1 hr12,
         (webster_coupling_window_quarter_bound p hp0 hp1).2,
         webster_complex_phase_unitarity theta z⟩

end UHFT.WebsterAcousticHorn10

#print axioms UHFT.WebsterAcousticHorn10.webster_exp_suppression_antitone
#print axioms UHFT.WebsterAcousticHorn10.webster_log_scale_composition
#print axioms UHFT.WebsterAcousticHorn10.webster_quadratic_form_nonneg
#print axioms UHFT.WebsterAcousticHorn10.webster_inverse_power_attenuation
#print axioms UHFT.WebsterAcousticHorn10.webster_sqrt_spectral_shift_gt
#print axioms UHFT.WebsterAcousticHorn10.webster_coupling_window_quarter_bound
#print axioms UHFT.WebsterAcousticHorn10.webster_mode_weighted_sum_nonneg
#print axioms UHFT.WebsterAcousticHorn10.webster_complex_phase_unitarity
#print axioms UHFT.WebsterAcousticHorn10.webster_discrete_symmetry_residue
#print axioms UHFT.WebsterAcousticHorn10.webster_canonical_closure
