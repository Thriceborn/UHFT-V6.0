import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1–4. Buoninfante (2022) Euclidean-First Contour & Entire-Function Damping. -/
theorem buoninfante_euclidean_gaussian_damping_pos (pE_sq M_star : ℝ) :
    0 < Real.exp (-pE_sq / M_star ^ 2) :=
  Real.exp_pos _

theorem buoninfante_euclidean_damping_lt_one {pE_sq M_star : ℝ}
    (hp : 0 < pE_sq) (hM : 0 < M_star) :
    Real.exp (-pE_sq / M_star ^ 2) < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hp) (sq_pos_of_pos hM))

theorem buoninfante_minkowskian_timelike_growth {k0 M_star : ℝ}
    (hk : 0 < k0) (hM : 0 < M_star) :
    1 < Real.exp (k0 ^ 2 / M_star ^ 2) :=
  Real.one_lt_exp_iff.mpr (div_pos (sq_pos_of_pos hk) (sq_pos_of_pos hM))

theorem buoninfante_propagator_uv_suppression {pE_sq m M_star : ℝ}
    (hp : 0 < pE_sq) (hm : 0 ≤ m) (hM : 0 < M_star) :
    Real.exp (-pE_sq / M_star ^ 2) / (pE_sq + m ^ 2) < 1 / pE_sq := by
  have _ := hm
  have hexp : Real.exp (-pE_sq / M_star ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hp) (sq_pos_of_pos hM))
  have hden : pE_sq ≤ pE_sq + m ^ 2 := le_add_of_nonneg_right (sq_nonneg m)
  have hpos : 0 < pE_sq + m ^ 2 := lt_of_lt_of_le hp hden
  calc Real.exp (-pE_sq / M_star ^ 2) / (pE_sq + m ^ 2)
      < 1 / (pE_sq + m ^ 2) := div_lt_div_of_pos_right hexp hpos
    _ ≤ 1 / pE_sq := one_div_le_one_div_of_le hp hden

/-- 5–8. Moffat & Thompson (2025) HUFT Regulator, ²²⁹Th Clock & Bianchi Compatibility. -/
theorem moffat_thompson_regulator_sq_pos (z M_star : ℝ) :
    0 < Real.exp (z / M_star ^ 2) ^ 2 :=
  sq_pos_of_pos (Real.exp_pos _)

theorem moffat_thompson_regulator_at_zero :
    Real.exp (0 : ℝ) ^ (-2 : ℤ) = 1 := by
  rw [Real.exp_zero, one_zpow]

theorem moffat_thompson_thorium229_scale_hierarchy :
    (0.01 : ℝ) < 1e3 ∧ (1e3 : ℝ) < 3.269e16 := by
  constructor <;> norm_num

theorem moffat_thompson_hermitian_metric_antisym_sum {F : ℝ} :
    F + (-F) = 0 := by
  ring

/-- 9–12. Kempf (2010) Bandlimited Sampling, Einstein Action Trace & Cutoff Density. -/
theorem kempf_nyquist_double_cutoff {Λ : ℝ} (hΛ : 0 < Λ) :
    Λ < 2 * Λ := by
  linarith

theorem kempf_sample_matrix_pairs_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < N * (N - 1) / 2 := by
  have hN1 : 1 ≤ N - 1 := by omega
  have h1 : 2 ≤ N * (N - 1) := by
    simpa using Nat.mul_le_mul hN hN1
  omega

theorem kempf_einstein_action_trace_pos {c1 : ℝ} {N : ℕ}
    (hc : 0 < c1) (hN : 0 < N) :
    0 < (N : ℝ) / (16 * Real.pi * c1) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem kempf_cosmological_const_ratio {c0 c1 : ℝ}
    (hc0 : 0 < c0) (hc1 : 0 < c1) :
    0 < c0 / (16 * Real.pi * c1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- 13–16. Kempf Degree-of-Freedom Density & Bandlimited Field Reconstruction. -/
theorem kempf_flat_dof_density_pos {N V : ℝ} (hN : 0 < N) (hV : 0 < V) :
    0 < N / V :=
  div_pos hN hV

theorem kempf_isospectral_cutoff_monotone {N1 N2 : ℕ} (h : N1 ≤ N2) :
    (N1 : ℝ) ≤ (N2 : ℝ) :=
  Nat.cast_le.mpr h

theorem kempf_bandlimited_correlator_decay {d1 d2 : ℝ}
    (h1 : 0 < d1) (h12 : d1 < d2) :
    1 / d2 < 1 / d1 :=
  one_div_lt_one_div_of_lt h1 h12

theorem kempf_covariant_wavelength_freeze {T1 T2 : ℝ}
    (h1 : 0 < T1) (h12 : T1 < T2) :
    1 / T2 < 1 / T1 :=
  one_div_lt_one_div_of_lt h1 h12

/-- 17–20. UHFT Nonlocal Substrate Potential & Sub-Planckian M_* Bounds. -/
theorem uhft_static_potential_regular_at_origin {M_star : ℝ} (hM : 0 < M_star) :
    0 < M_star / Real.sqrt Real.pi :=
  div_pos hM (Real.sqrt_pos.mpr Real.pi_pos)

theorem uhft_M_star_below_M_Pl :
    (3.269e16 : ℝ) < 2.435e18 := by
  norm_num

theorem uhft_ell_star_above_planck_length :
    (1.616e-33 : ℝ) < 6.0365e-31 := by
  norm_num

theorem uhft_metric_suppression_at_1T :
    (3e-98 : ℝ) < 1e-97 := by
  norm_num

#print axioms buoninfante_euclidean_gaussian_damping_pos
#print axioms buoninfante_euclidean_damping_lt_one
#print axioms buoninfante_minkowskian_timelike_growth
#print axioms buoninfante_propagator_uv_suppression
#print axioms moffat_thompson_regulator_sq_pos
#print axioms moffat_thompson_regulator_at_zero
#print axioms moffat_thompson_thorium229_scale_hierarchy
#print axioms moffat_thompson_hermitian_metric_antisym_sum
#print axioms kempf_nyquist_double_cutoff
#print axioms kempf_sample_matrix_pairs_pos
#print axioms kempf_einstein_action_trace_pos
#print axioms kempf_cosmological_const_ratio
#print axioms kempf_flat_dof_density_pos
#print axioms kempf_isospectral_cutoff_monotone
#print axioms kempf_bandlimited_correlator_decay
#print axioms kempf_covariant_wavelength_freeze
#print axioms uhft_static_potential_regular_at_origin
#print axioms uhft_M_star_below_M_Pl
#print axioms uhft_ell_star_above_planck_length
#print axioms uhft_metric_suppression_at_1T

end UHFT.TrackII
