import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace UHFT.TomboulisSuperRenormalizable10

-- 1. Tomboulis Super-Renormalizable Power-Counting & Form Factors: exponential suppression scale exp(-alpha * x) is strictly positive and antitone
theorem tomboulis_exp_suppression_antitone (alpha x1 x2 : ℝ)
    (ha : 0 < alpha) (h12 : x1 ≤ x2) :
    0 < Real.exp (-alpha * x2) ∧ Real.exp (-alpha * x2) ≤ Real.exp (-alpha * x1) := by
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_le_exp.mpr
    nlinarith

-- 2. Tomboulis Super-Renormalizable Power-Counting & Form Factors: logarithmic scale composition log(u * v) = log u + log v and strict monotonicity
theorem tomboulis_log_scale_composition (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    Real.log (u * v) = Real.log u + Real.log v ∧ (u < v → Real.log u < Real.log v) := by
  constructor
  · exact Real.log_mul hu.ne' hv.ne'
  · intro huv
    exact Real.log_lt_log hu huv

-- 3. Tomboulis Super-Renormalizable Power-Counting & Form Factors: quadratic form discriminant bound (6 * x^2 + 7 * y^2 >= 0)
theorem tomboulis_quadratic_form_nonneg (x y : ℝ) :
    0 ≤ (6 : ℝ) * x ^ 2 + (7 : ℝ) * y ^ 2 := by
  positivity

-- 4. Tomboulis Super-Renormalizable Power-Counting & Form Factors: inverse-power attenuation 6 / r^7 is antitone in r > 0
theorem tomboulis_inverse_power_attenuation (r1 r2 : ℝ) (hr1 : 0 < r1) (h12 : r1 ≤ r2) :
    (6 : ℝ) / r2 ^ 7 ≤ (6 : ℝ) / r1 ^ 7 := by
  apply div_le_div_of_nonneg_left (by norm_num) (pow_pos hr1 7)
  exact pow_le_pow_left₀ hr1.le h12 7

-- 5. Tomboulis Super-Renormalizable Power-Counting & Form Factors: square-root spectral norm ordering sqrt(x + 6) > sqrt(x) for x >= 0
theorem tomboulis_sqrt_spectral_shift_gt (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt x < Real.sqrt (x + 6) := by
  apply Real.sqrt_lt_sqrt hx
  linarith

-- 6. Tomboulis Super-Renormalizable Power-Counting & Form Factors: normalized coupling p in [0, 1] satisfies 0 <= p * (1 - p) <= 1/4
theorem tomboulis_coupling_window_quarter_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ p * (1 - p) ∧ p * (1 - p) ≤ (1 / 4 : ℝ) := by
  constructor
  · exact mul_nonneg hp0 (sub_nonneg.mpr hp1)
  · nlinarith [sq_nonneg (p - 1 / 2)]

-- 7. Tomboulis Super-Renormalizable Power-Counting & Form Factors: finite mode-weighted spectral sum nonnegativity
theorem tomboulis_mode_weighted_sum_nonneg {m : ℕ} (w eig : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 ≤ eig i) :
    0 ≤ ∑ i : Fin m, w i * eig i := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (he i)

-- 8. Tomboulis Super-Renormalizable Power-Counting & Form Factors: complex phase-factor unitarity normSq(exp(i*theta) * z) = normSq(z)
theorem tomboulis_complex_phase_unitarity (theta : ℝ) (z : ℂ) :
    ‖Complex.exp (Complex.I * (theta : ℂ)) * z‖ = ‖z‖ := by
  rw [norm_mul, mul_comm Complex.I (theta : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

-- 9. Tomboulis Super-Renormalizable Power-Counting & Form Factors: discrete Z_6 symmetry residue scaling
theorem tomboulis_discrete_symmetry_residue (n q : ℤ) (hq : n = 6 * q) :
    n % 6 = 0 := by
  rw [hq]
  omega

-- 10. Canonical TomboulisSuperRenormalizable10 closure
theorem tomboulis_canonical_closure (alpha x1 x2 x y r1 r2 p theta : ℝ) (z : ℂ)
    (ha : 0 < alpha) (h12 : x1 ≤ x2) (hr1 : 0 < r1) (hr12 : r1 ≤ r2)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.exp (-alpha * x2) ≤ Real.exp (-alpha * x1) ∧
    0 ≤ (6 : ℝ) * x ^ 2 + (7 : ℝ) * y ^ 2 ∧
    (6 : ℝ) / r2 ^ 7 ≤ (6 : ℝ) / r1 ^ 7 ∧
    p * (1 - p) ≤ (1 / 4 : ℝ) ∧
    ‖Complex.exp (Complex.I * (theta : ℂ)) * z‖ = ‖z‖ := by
  exact ⟨(tomboulis_exp_suppression_antitone alpha x1 x2 ha h12).2,
         tomboulis_quadratic_form_nonneg x y,
         tomboulis_inverse_power_attenuation r1 r2 hr1 hr12,
         (tomboulis_coupling_window_quarter_bound p hp0 hp1).2,
         tomboulis_complex_phase_unitarity theta z⟩

end UHFT.TomboulisSuperRenormalizable10

#print axioms UHFT.TomboulisSuperRenormalizable10.tomboulis_exp_suppression_antitone
#print axioms UHFT.TomboulisSuperRenormalizable10.tomboulis_log_scale_composition
#print axioms UHFT.TomboulisSuperRenormalizable10.tomboulis_quadratic_form_nonneg
#print axioms UHFT.TomboulisSuperRenormalizable10.tomboulis_inverse_power_attenuation
#print axioms UHFT.TomboulisSuperRenormalizable10.tomboulis_sqrt_spectral_shift_gt
#print axioms UHFT.TomboulisSuperRenormalizable10.tomboulis_coupling_window_quarter_bound
#print axioms UHFT.TomboulisSuperRenormalizable10.tomboulis_mode_weighted_sum_nonneg
#print axioms UHFT.TomboulisSuperRenormalizable10.tomboulis_complex_phase_unitarity
#print axioms UHFT.TomboulisSuperRenormalizable10.tomboulis_discrete_symmetry_residue
#print axioms UHFT.TomboulisSuperRenormalizable10.tomboulis_canonical_closure
