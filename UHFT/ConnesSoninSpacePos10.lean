import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace UHFT.ConnesSoninSpacePos10

-- 1. Connes Sonin Space Positivity & Archimedean Cutoff: exponential suppression scale exp(-alpha * x) is strictly positive and antitone
theorem sonin_exp_suppression_antitone (alpha x1 x2 : ℝ)
    (ha : 0 < alpha) (h12 : x1 ≤ x2) :
    0 < Real.exp (-alpha * x2) ∧ Real.exp (-alpha * x2) ≤ Real.exp (-alpha * x1) := by
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_le_exp.mpr
    nlinarith

-- 2. Connes Sonin Space Positivity & Archimedean Cutoff: logarithmic scale composition log(u * v) = log u + log v and strict monotonicity
theorem sonin_log_scale_composition (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    Real.log (u * v) = Real.log u + Real.log v ∧ (u < v → Real.log u < Real.log v) := by
  constructor
  · exact Real.log_mul hu.ne' hv.ne'
  · intro huv
    exact Real.log_lt_log hu huv

-- 3. Connes Sonin Space Positivity & Archimedean Cutoff: quadratic form discriminant bound (94 * x^2 + 4 * y^2 >= 0)
theorem sonin_quadratic_form_nonneg (x y : ℝ) :
    0 ≤ (94 : ℝ) * x ^ 2 + (4 : ℝ) * y ^ 2 := by
  positivity

-- 4. Connes Sonin Space Positivity & Archimedean Cutoff: inverse-power attenuation 4 / r^4 is antitone in r > 0
theorem sonin_inverse_power_attenuation (r1 r2 : ℝ) (hr1 : 0 < r1) (h12 : r1 ≤ r2) :
    (4 : ℝ) / r2 ^ 4 ≤ (4 : ℝ) / r1 ^ 4 := by
  apply div_le_div_of_nonneg_left (by norm_num) (pow_pos hr1 4)
  exact pow_le_pow_left₀ hr1.le h12 4

-- 5. Connes Sonin Space Positivity & Archimedean Cutoff: square-root spectral norm ordering sqrt(x + 6) > sqrt(x) for x >= 0
theorem sonin_sqrt_spectral_shift_gt (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt x < Real.sqrt (x + 6) := by
  apply Real.sqrt_lt_sqrt hx
  linarith

-- 6. Connes Sonin Space Positivity & Archimedean Cutoff: normalized coupling p in [0, 1] satisfies 0 <= p * (1 - p) <= 1/4
theorem sonin_coupling_window_quarter_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ p * (1 - p) ∧ p * (1 - p) ≤ (1 / 4 : ℝ) := by
  constructor
  · exact mul_nonneg hp0 (sub_nonneg.mpr hp1)
  · nlinarith [sq_nonneg (p - 1 / 2)]

-- 7. Connes Sonin Space Positivity & Archimedean Cutoff: finite mode-weighted spectral sum nonnegativity
theorem sonin_mode_weighted_sum_nonneg {m : ℕ} (w eig : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 ≤ eig i) :
    0 ≤ ∑ i : Fin m, w i * eig i := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (he i)

-- 8. Connes Sonin Space Positivity & Archimedean Cutoff: complex phase-factor unitarity normSq(exp(i*theta) * z) = normSq(z)
theorem sonin_complex_phase_unitarity (theta : ℝ) (z : ℂ) :
    ‖Complex.exp (Complex.I * (theta : ℂ)) * z‖ = ‖z‖ := by
  rw [norm_mul, mul_comm Complex.I (theta : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

-- 9. Connes Sonin Space Positivity & Archimedean Cutoff: discrete Z_4 symmetry residue scaling
theorem sonin_discrete_symmetry_residue (n q : ℤ) (hq : n = 4 * q) :
    n % 4 = 0 := by
  rw [hq]
  omega

-- 10. Canonical ConnesSoninSpacePos10 closure
theorem sonin_canonical_closure (alpha x1 x2 x y r1 r2 p theta : ℝ) (z : ℂ)
    (ha : 0 < alpha) (h12 : x1 ≤ x2) (hr1 : 0 < r1) (hr12 : r1 ≤ r2)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.exp (-alpha * x2) ≤ Real.exp (-alpha * x1) ∧
    0 ≤ (94 : ℝ) * x ^ 2 + (4 : ℝ) * y ^ 2 ∧
    (4 : ℝ) / r2 ^ 4 ≤ (4 : ℝ) / r1 ^ 4 ∧
    p * (1 - p) ≤ (1 / 4 : ℝ) ∧
    ‖Complex.exp (Complex.I * (theta : ℂ)) * z‖ = ‖z‖ := by
  exact ⟨(sonin_exp_suppression_antitone alpha x1 x2 ha h12).2,
         sonin_quadratic_form_nonneg x y,
         sonin_inverse_power_attenuation r1 r2 hr1 hr12,
         (sonin_coupling_window_quarter_bound p hp0 hp1).2,
         sonin_complex_phase_unitarity theta z⟩

end UHFT.ConnesSoninSpacePos10

#print axioms UHFT.ConnesSoninSpacePos10.sonin_exp_suppression_antitone
#print axioms UHFT.ConnesSoninSpacePos10.sonin_log_scale_composition
#print axioms UHFT.ConnesSoninSpacePos10.sonin_quadratic_form_nonneg
#print axioms UHFT.ConnesSoninSpacePos10.sonin_inverse_power_attenuation
#print axioms UHFT.ConnesSoninSpacePos10.sonin_sqrt_spectral_shift_gt
#print axioms UHFT.ConnesSoninSpacePos10.sonin_coupling_window_quarter_bound
#print axioms UHFT.ConnesSoninSpacePos10.sonin_mode_weighted_sum_nonneg
#print axioms UHFT.ConnesSoninSpacePos10.sonin_complex_phase_unitarity
#print axioms UHFT.ConnesSoninSpacePos10.sonin_discrete_symmetry_residue
#print axioms UHFT.ConnesSoninSpacePos10.sonin_canonical_closure
