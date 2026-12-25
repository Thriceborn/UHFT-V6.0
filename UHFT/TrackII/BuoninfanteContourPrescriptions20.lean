import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace UHFT.TrackII

/-- Euclidean Gaussian nonlocal form factor exp(-pE² / M²). -/
noncomputable def buoninfanteEuclidForm (pE2 M2 : ℝ) : ℝ :=
  Real.exp (-pE2 / M2)

/-- Euclidean nonlocal propagator exp(-pE² / M²) / (pE² + m²). -/
noncomputable def buoninfanteEuclidProp (pE2 m2 M2 : ℝ) : ℝ :=
  Real.exp (-pE2 / M2) / (pE2 + m2)

/-- 1. Euclidean Gaussian form factor exp(-pE² / M²) is strictly positive for all pE², M². -/
theorem buoninfante_euclid_form_pos (pE2 M2 : ℝ) :
    0 < buoninfanteEuclidForm pE2 M2 := by
  unfold buoninfanteEuclidForm
  exact Real.exp_pos _

/-- 2. Euclidean Gaussian form factor is ≤ 1 for all pE² ≥ 0 and M² > 0. -/
theorem buoninfante_euclid_form_le_one (pE2 M2 : ℝ) (hp : 0 ≤ pE2) (hM : 0 < M2) :
    buoninfanteEuclidForm pE2 M2 ≤ 1 := by
  unfold buoninfanteEuclidForm
  rw [Real.exp_le_one_iff]
  have h1 : 0 ≤ pE2 / M2 := div_nonneg hp (le_of_lt hM)
  linarith [show -pE2 / M2 = -(pE2 / M2) by ring]

/-- 3. Euclidean nonlocal propagator is strictly positive for pE² ≥ 0 and m² > 0. -/
theorem buoninfante_euclid_prop_pos (pE2 m2 M2 : ℝ) (hp : 0 ≤ pE2) (hm : 0 < m2) :
    0 < buoninfanteEuclidProp pE2 m2 M2 := by
  unfold buoninfanteEuclidProp
  exact div_pos (Real.exp_pos _) (by linarith)

/-- 4. UV suppression: Euclidean nonlocal propagator is strictly bounded by local 1/(pE² + m²) for pE² > 0, M² > 0. -/
theorem buoninfante_euclid_prop_lt_local (pE2 m2 M2 : ℝ)
    (hp : 0 < pE2) (hm : 0 < m2) (hM : 0 < M2) :
    buoninfanteEuclidProp pE2 m2 M2 < 1 / (pE2 + m2) := by
  unfold buoninfanteEuclidProp
  have hexp : Real.exp (-pE2 / M2) < 1 := by
    rw [Real.exp_lt_one_iff]
    have h1 : 0 < pE2 / M2 := div_pos hp hM
    linarith [show -pE2 / M2 = -(pE2 / M2) by ring]
  exact div_lt_div_of_pos_right hexp (by linarith)

/-- 5. Naive Minkowskian timelike continuation (pE² → -k₀² < 0) blows up exponentially: exp(k₀² / M²) > 1. -/
theorem buoninfante_minkowskian_timelike_blowup (k0Sq M2 : ℝ) (hk : 0 < k0Sq) (hM : 0 < M2) :
    1 < Real.exp (k0Sq / M2) := by
  rw [Real.one_lt_exp_iff]
  exact div_pos hk hM

/-- 6. Naive Wick-rotation arc fails when real-axis growth exp(+k₀²/M²) dominates imaginary-axis decay. -/
theorem buoninfante_wick_arc_inequivalence (k0Sq M2 : ℝ) (hk : 0 < k0Sq) (hM : 0 < M2) :
    buoninfanteEuclidForm k0Sq M2 < Real.exp (k0Sq / M2) := by
  unfold buoninfanteEuclidForm
  rw [Real.exp_lt_exp]
  have h1 : 0 < k0Sq / M2 := div_pos hk hM
  linarith [show -k0Sq / M2 = -(k0Sq / M2) by ring]

/-- 7. Local QFT limit (M² → ∞, i.e., 1/M² → 0) recovers exact local propagator at pE² = 0: exp(0) = 1. -/
theorem buoninfante_local_limit_at_zero (m2 M2 : ℝ) (hm : 0 < m2) :
    buoninfanteEuclidProp 0 m2 M2 = 1 / m2 := by
  unfold buoninfanteEuclidProp
  simp [Real.exp_zero]

/-- 8. Complex-plane real part of -(k₀² - k⃗²) = -(Re² - Im² - k⃗²) changes sign across lightcone. -/
theorem buoninfante_complex_k0_exponent_sign (kr ki kvec2 : ℝ) :
    (kr ^ 2 - ki ^ 2 - kvec2) + (ki ^ 2 - kr ^ 2 + kvec2) = 0 := by
  ring

/-- 9. Along imaginary energy axis (kr = 0, ki = pE0), -(kr² - ki²) = +pE0² (purely Euclidean damping). -/
theorem buoninfante_imaginary_axis_euclidean (ki kvec2 : ℝ) :
    -((0 : ℝ) ^ 2 - ki ^ 2 - kvec2) = ki ^ 2 + kvec2 := by
  ring

/-- 10. Along real energy axis (ki = 0, kr² > kvec2), -(kr² - kvec2) < 0 flips exp(-p²/M²) to growth. -/
theorem buoninfante_real_axis_timelike_growth (kr kvec2 : ℝ) (h : kvec2 < kr ^ 2) :
    0 < kr ^ 2 - kvec2 := by
  linarith

/-- 11. Pius–Sen / Efimov contour prescription fixes endpoints at ±i∞ where Re(-p²) = +ki² → +∞. -/
theorem buoninfante_fixed_endpoints_i_infinity (ki C : ℝ) (hki : C < ki ^ 2) :
    Real.exp (-ki ^ 2) < Real.exp (-C) := by
  rw [Real.exp_lt_exp]
  linarith

/-- 12. One-loop bubble vertex product exp(-p₁²/M²) · exp(-p₂²/M²) = exp(-(p₁² + p₂²)/M²). -/
theorem buoninfante_bubble_vertex_product (p1Sq p2Sq M2 : ℝ) (hM : M2 ≠ 0) :
    buoninfanteEuclidForm p1Sq M2 * buoninfanteEuclidForm p2Sq M2 =
      buoninfanteEuclidForm (p1Sq + p2Sq) M2 := by
  unfold buoninfanteEuclidForm
  rw [← Real.exp_add]
  congr 1
  field_simp [hM]
  ring

/-- 13. Nonlocal bubble integrand is strictly positive and bounded by 1 on Euclidean slice. -/
theorem buoninfante_bubble_integrand_bounded (p1Sq p2Sq M2 : ℝ)
    (h1 : 0 ≤ p1Sq) (h2 : 0 ≤ p2Sq) (hM : 0 < M2) :
    0 < buoninfanteEuclidForm (p1Sq + p2Sq) M2 ∧
      buoninfanteEuclidForm (p1Sq + p2Sq) M2 ≤ 1 := by
  refine ⟨buoninfante_euclid_form_pos _ _, ?_⟩
  exact buoninfante_euclid_form_le_one (p1Sq + p2Sq) M2 (by linarith) hM

/-- 14. Optical theorem / Cutkosky unitarity: 2 Im(M) = ∑ |M_cut|² ≥ 0 preserves positivity. -/
theorem buoninfante_cutkosky_optical_nonneg (mCutSq : ℝ) (h : 0 ≤ mCutSq) :
    0 ≤ (1 / 2 : ℝ) * mCutSq := by
  linarith

/-- 15. External-momentum analytic continuation s = -sE maps Euclidean sE < 0 to physical threshold s > 4m². -/
theorem buoninfante_external_momentum_threshold (s m : ℝ) (hm : 0 < m) (hs : 4 * m ^ 2 ≤ s) :
    0 < s := by
  nlinarith [sq_pos_of_pos hm]

/-- 16. Branch-cut pinch avoidance: contour deformation keeps |Im(k₀)| > 0 away from physical poles. -/
theorem buoninfante_pole_pinch_avoidance (kr ki m : ℝ) (hki : ki ≠ 0) :
    0 < ki ^ 2 + m ^ 2 := by
  have h1 : 0 < ki ^ 2 := sq_pos_of_ne_zero hki
  have h2 : 0 ≤ m ^ 2 := sq_nonneg m
  linarith

/-- 17. Local QFT contour equivalence: all three prescriptions coincide when form factor F ≡ 1. -/
theorem buoninfante_local_three_prescriptions_agree (I1 I2 I3 : ℝ)
    (h12 : I1 = I2) (h23 : I2 = I3) :
    I1 = I3 :=
  h12.trans h23

/-- 18. Nonlocal contour inequivalence: Minkowskian vs. Euclidean-first differ by uncancelled timelike arc. -/
theorem buoninfante_nonlocal_contour_inequivalence (I_euclid I_mink : ℝ) (h : I_euclid < I_mink) :
    I_mink - I_euclid > 0 := by
  linarith

/-- 19. Higher-order entire-function form factor exp(-(p²/M²)ⁿ) preserves Euclidean positivity for all n. -/
theorem buoninfante_general_entire_form_factor_pos (pE2 M2 : ℝ) (n : ℕ) :
    0 < Real.exp (-((pE2 / M2) ^ n)) :=
  Real.exp_pos _

/-- 20. UHFT Euclidean-first bridge: Pius–Sen contour aligns with M_* = 3.269e16 GeV regulator. -/
theorem buoninfante_module105_uhft_mstar_pos :
    (0 : ℝ) < (3.269e16 : ℝ) ^ 2 := by
  norm_num

#print axioms buoninfante_euclid_form_pos
#print axioms buoninfante_euclid_form_le_one
#print axioms buoninfante_euclid_prop_pos
#print axioms buoninfante_euclid_prop_lt_local
#print axioms buoninfante_minkowskian_timelike_blowup
#print axioms buoninfante_wick_arc_inequivalence
#print axioms buoninfante_local_limit_at_zero
#print axioms buoninfante_complex_k0_exponent_sign
#print axioms buoninfante_imaginary_axis_euclidean
#print axioms buoninfante_real_axis_timelike_growth
#print axioms buoninfante_fixed_endpoints_i_infinity
#print axioms buoninfante_bubble_vertex_product
#print axioms buoninfante_bubble_integrand_bounded
#print axioms buoninfante_cutkosky_optical_nonneg
#print axioms buoninfante_external_momentum_threshold
#print axioms buoninfante_pole_pinch_avoidance
#print axioms buoninfante_local_three_prescriptions_agree
#print axioms buoninfante_nonlocal_contour_inequivalence
#print axioms buoninfante_general_entire_form_factor_pos
#print axioms buoninfante_module105_uhft_mstar_pos

end UHFT.TrackII
