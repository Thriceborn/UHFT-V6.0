import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace UHFT.BekensteinHawkingHolographicEntropy20

noncomputable def kerrRPlus (M a : ℝ) : ℝ :=
  M + Real.sqrt (M ^ 2 - a ^ 2)

noncomputable def kerrSurfaceGravity (M a : ℝ) : ℝ :=
  Real.sqrt (M ^ 2 - a ^ 2) / (2 * M * kerrRPlus M a)

noncomputable def kerrHorizonArea (M a : ℝ) : ℝ :=
  8 * Real.pi * M * kerrRPlus M a

noncomputable def bekensteinHawkingEntropy (A lPl : ℝ) : ℝ :=
  A / (4 * lPl ^ 2)

noncomputable def hawkingTemperature (kappa : ℝ) : ℝ :=
  kappa / (2 * Real.pi)

-- 1. Kerr event horizon area A_H = 8 * pi * M * r_+ lies between the extremal (8 * pi * M^2)
--    and Schwarzschild (16 * pi * M^2) limits for 0 <= M and a^2 <= M^2
theorem kerr_horizon_area_bounds (M a : ℝ) (hM : 0 ≤ M) (hsub : a ^ 2 ≤ M ^ 2) :
    8 * Real.pi * M ^ 2 ≤ kerrHorizonArea M a ∧ kerrHorizonArea M a ≤ 16 * Real.pi * M ^ 2 := by
  unfold kerrHorizonArea kerrRPlus
  have _ := hsub
  have hsq0 : 0 ≤ Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_nonneg _
  have hsqM : Real.sqrt (M ^ 2 - a ^ 2) ≤ M := by
    rw [Real.sqrt_le_left hM]
    nlinarith [sq_nonneg a]
  have hpiM : 0 ≤ 8 * Real.pi * M := mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hM
  constructor
  · calc 8 * Real.pi * M ^ 2 = (8 * Real.pi * M) * M := by ring
      _ ≤ (8 * Real.pi * M) * (M + Real.sqrt (M ^ 2 - a ^ 2)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hsq0) hpiM
  · calc (8 * Real.pi * M) * (M + Real.sqrt (M ^ 2 - a ^ 2))
        ≤ (8 * Real.pi * M) * (2 * M) :=
          mul_le_mul_of_nonneg_left (by linarith) hpiM
      _ = 16 * Real.pi * M ^ 2 := by ring

-- 2. Bekenstein-Hawking entropy S_BH = A / (4 * l_Pl^2) is strictly positive for A > 0 and l_Pl > 0
theorem bekenstein_hawking_entropy_pos (A lPl : ℝ) (hA : 0 < A) (hl : 0 < lPl) :
    0 < bekensteinHawkingEntropy A lPl := by
  unfold bekensteinHawkingEntropy
  positivity

-- 3. In the Schwarzschild (zero-spin) limit, Bekenstein-Hawking entropy equals 4 * pi * M^2 / l_Pl^2
theorem kerr_entropy_schwarzschild_exact (M lPl : ℝ) (hM : 0 ≤ M) :
    bekensteinHawkingEntropy (kerrHorizonArea M 0) lPl = 4 * Real.pi * M ^ 2 / lPl ^ 2 := by
  unfold bekensteinHawkingEntropy kerrHorizonArea kerrRPlus
  rw [show M ^ 2 - (0 : ℝ) ^ 2 = M ^ 2 by ring, Real.sqrt_sq hM]
  by_cases hl : lPl = 0
  · subst hl
    simp
  · field_simp [hl]
    ring

-- 4. In the extremal Kerr limit (a^2 = M^2), Bekenstein-Hawking entropy halves to 2 * pi * M^2 / l_Pl^2
theorem kerr_entropy_extremal_exact (M a lPl : ℝ) (hext : a ^ 2 = M ^ 2) :
    bekensteinHawkingEntropy (kerrHorizonArea M a) lPl = 2 * Real.pi * M ^ 2 / lPl ^ 2 := by
  unfold bekensteinHawkingEntropy kerrHorizonArea kerrRPlus
  rw [show M ^ 2 - a ^ 2 = 0 by linarith, Real.sqrt_zero, add_zero]
  by_cases hl : lPl = 0
  · subst hl
    simp
  · field_simp [hl]
    ring

-- 5. Sub-extremal Kerr black holes (M > 0, a^2 < M^2) have strictly positive Hawking temperature
theorem hawking_temperature_kerr_pos (M a : ℝ) (hM : 0 < M) (hsub : a ^ 2 < M ^ 2) :
    0 < hawkingTemperature (kerrSurfaceGravity M a) := by
  unfold hawkingTemperature kerrSurfaceGravity kerrRPlus
  have hsq : 0 < Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hsub)
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

-- 6. Bekenstein-Hawking entropy is strictly monotone in horizon area A1 < A2 for l_Pl > 0
theorem bekenstein_hawking_entropy_monotone_area (A1 A2 lPl : ℝ)
    (hl : 0 < lPl) (hlt : A1 < A2) :
    bekensteinHawkingEntropy A1 lPl < bekensteinHawkingEntropy A2 lPl := by
  unfold bekensteinHawkingEntropy
  exact div_lt_div_of_pos_right hlt (by positivity)

-- 7. For fixed area A > 0, increasing the Planck length 0 < l1 < l2 strictly lowers entropy
theorem bekenstein_hawking_entropy_antitone_lPl (A l1 l2 : ℝ)
    (hA : 0 < A) (hl1 : 0 < l1) (hlt : l1 < l2) :
    bekensteinHawkingEntropy A l2 < bekensteinHawkingEntropy A l1 := by
  unfold bekensteinHawkingEntropy
  have hsq : l1 ^ 2 < l2 ^ 2 := by nlinarith
  have hden1 : 0 < 4 * l1 ^ 2 := by positivity
  have hdenlt : 4 * l1 ^ 2 < 4 * l2 ^ 2 := by linarith
  exact div_lt_div_of_pos_left hA hden1 hdenlt

-- 8. Schwarzschild (zero-spin) Hawking temperature equals 1 / (8 * pi * M) for M > 0
theorem hawking_temperature_schwarzschild_exact (M : ℝ) (hM : 0 < M) :
    hawkingTemperature (kerrSurfaceGravity M 0) = 1 / (8 * Real.pi * M) := by
  unfold hawkingTemperature kerrSurfaceGravity kerrRPlus
  rw [show M ^ 2 - (0 : ℝ) ^ 2 = M ^ 2 by ring, Real.sqrt_sq hM.le]
  rw [show M + M = 2 * M by ring, div_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

-- 9. Extremal Kerr black holes (a^2 = M^2) have zero Hawking temperature
theorem hawking_temperature_extremal_vanishes (M a : ℝ) (hext : a ^ 2 = M ^ 2) :
    hawkingTemperature (kerrSurfaceGravity M a) = 0 := by
  unfold hawkingTemperature kerrSurfaceGravity
  rw [show M ^ 2 - a ^ 2 = 0 by linarith, Real.sqrt_zero, zero_div, zero_div]

-- 10. Rescaling mass and spin by k >= 0 scales Kerr Bekenstein-Hawking entropy quadratically by k^2
theorem kerr_entropy_scale_quadratic_mass (k M a lPl : ℝ) (hk : 0 ≤ k) :
    bekensteinHawkingEntropy (kerrHorizonArea (k * M) (k * a)) lPl =
      k ^ 2 * bekensteinHawkingEntropy (kerrHorizonArea M a) lPl := by
  unfold bekensteinHawkingEntropy kerrHorizonArea kerrRPlus
  have hsq : Real.sqrt ((k * M) ^ 2 - (k * a) ^ 2) = k * Real.sqrt (M ^ 2 - a ^ 2) := by
    rw [show (k * M) ^ 2 - (k * a) ^ 2 = k ^ 2 * (M ^ 2 - a ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]
  rw [hsq]
  ring

noncomputable def bekensteinBound (R E : ℝ) : ℝ :=
  2 * Real.pi * R * E

noncomputable def sphericalHorizonArea (R : ℝ) : ℝ :=
  4 * Real.pi * R ^ 2

-- 11. Holographic entropy bound monotonicity: if S <= S_BH(A, l_Pl) and A <= A_bound,
--     then S <= S_BH(A_bound, l_Pl) for l_Pl > 0
theorem holographic_entropy_bound_monotone (S A A_bound lPl : ℝ)
    (hl : 0 < lPl) (hS : S ≤ bekensteinHawkingEntropy A lPl) (hA : A ≤ A_bound) :
    S ≤ bekensteinHawkingEntropy A_bound lPl := by
  unfold bekensteinHawkingEntropy at *
  have hden : 0 < 4 * lPl ^ 2 := by positivity
  have hdiv : A / (4 * lPl ^ 2) ≤ A_bound / (4 * lPl ^ 2) :=
    div_le_div_of_nonneg_right hA hden.le
  linarith

-- 12. The universal Bekenstein bound 2 * pi * R * E is strictly positive for R > 0 and E > 0
theorem bekenstein_universal_bound_pos (R E : ℝ) (hR : 0 < R) (hE : 0 < E) :
    0 < bekensteinBound R E := by
  unfold bekensteinBound
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

-- 13. Schwarzschild saturation of the Bekenstein bound: at R = 2*M and E = M (with M >= 0, l_Pl = 1),
--     2 * pi * R * E equals the Schwarzschild Bekenstein-Hawking entropy 4 * pi * M^2
theorem bekenstein_bound_schwarzschild_saturation (M : ℝ) (hM : 0 ≤ M) :
    bekensteinBound (2 * M) M = bekensteinHawkingEntropy (kerrHorizonArea M 0) 1 := by
  unfold bekensteinBound bekensteinHawkingEntropy kerrHorizonArea kerrRPlus
  rw [show M ^ 2 - (0 : ℝ) ^ 2 = M ^ 2 by ring, Real.sqrt_sq hM]
  ring

-- 14. Exact Kerr thermodynamic product: 2 * T_H * S_BH (with l_Pl = 1) equals sqrt(M^2 - a^2)
--     for M > 0 and a^2 <= M^2
theorem kerr_hawking_temperature_entropy_product (M a : ℝ) (hM : 0 < M) (hsub : a ^ 2 ≤ M ^ 2) :
    2 * hawkingTemperature (kerrSurfaceGravity M a) *
      bekensteinHawkingEntropy (kerrHorizonArea M a) 1 = Real.sqrt (M ^ 2 - a ^ 2) := by
  unfold hawkingTemperature kerrSurfaceGravity bekensteinHawkingEntropy kerrHorizonArea kerrRPlus
  have hsq0 : 0 ≤ Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_nonneg _
  have hrp : 0 < M + Real.sqrt (M ^ 2 - a ^ 2) := by linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have _ := hsub
  field_simp [hM.ne', hrp.ne', hpi]
  ring

-- 15. Cosmological holographic area law: for 0 <= R1 < R2 and l_Pl > 0, a larger spherical
--     horizon radius strictly increases Bekenstein-Hawking entropy
theorem cosmic_horizon_entropy_monotone_radius (R1 R2 lPl : ℝ)
    (hR1 : 0 ≤ R1) (hlt : R1 < R2) (hl : 0 < lPl) :
    bekensteinHawkingEntropy (sphericalHorizonArea R1) lPl <
      bekensteinHawkingEntropy (sphericalHorizonArea R2) lPl := by
  unfold bekensteinHawkingEntropy sphericalHorizonArea
  have hsq : R1 ^ 2 < R2 ^ 2 := by nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnum : 4 * Real.pi * R1 ^ 2 < 4 * Real.pi * R2 ^ 2 :=
    mul_lt_mul_of_pos_left hsq (by positivity)
  exact div_lt_div_of_pos_right hnum (by positivity)

-- 16. Bekenstein-Hawking entropy is non-negative for A >= 0 and l_Pl >= 0
theorem bekenstein_hawking_entropy_nonneg (A lPl : ℝ) (hA : 0 ≤ A) (hl : 0 ≤ lPl) :
    0 ≤ bekensteinHawkingEntropy A lPl := by
  unfold bekensteinHawkingEntropy
  positivity

-- 17. Linear radial scaling of the universal Bekenstein bound: S_B(c * R, E) = c * S_B(R, E)
theorem bekenstein_bound_scale_radial (c R E : ℝ) :
    bekensteinBound (c * R) E = c * bekensteinBound R E := by
  unfold bekensteinBound
  ring

-- 18. Quadratic scaling of spherical holographic entropy under radius rescaling R |-> k * R
theorem spherical_horizon_entropy_scale_quadratic (k R lPl : ℝ) :
    bekensteinHawkingEntropy (sphericalHorizonArea (k * R)) lPl =
      k ^ 2 * bekensteinHawkingEntropy (sphericalHorizonArea R) lPl := by
  unfold bekensteinHawkingEntropy sphericalHorizonArea
  ring

-- 19. Extremal Kerr entropy (a^2 = M^2) is exactly half of Schwarzschild entropy (a = 0) at equal mass M >= 0
theorem kerr_entropy_extremal_half_schwarzschild (M a lPl : ℝ) (hM : 0 ≤ M) (hext : a ^ 2 = M ^ 2) :
    bekensteinHawkingEntropy (kerrHorizonArea M a) lPl =
      (1 / 2) * bekensteinHawkingEntropy (kerrHorizonArea M 0) lPl := by
  rw [kerr_entropy_extremal_exact M a lPl hext, kerr_entropy_schwarzschild_exact M lPl hM]
  ring

-- 20. Joint canonical closure bridging Kerr horizon area bounds, positive Bekenstein-Hawking entropy,
--     positive Hawking temperature, the exact 2 * T_H * S_BH product, and spherical horizon monotonicity
theorem bekenstein_hawking_holographic_canonical_closure
    (M a R1 R2 : ℝ) (hM : 0 < M) (hsub : a ^ 2 < M ^ 2) (hR1 : 0 ≤ R1) (hlt : R1 < R2) :
    8 * Real.pi * M ^ 2 ≤ kerrHorizonArea M a ∧
      0 < bekensteinHawkingEntropy (kerrHorizonArea M a) 1 ∧
      0 < hawkingTemperature (kerrSurfaceGravity M a) ∧
      2 * hawkingTemperature (kerrSurfaceGravity M a) *
        bekensteinHawkingEntropy (kerrHorizonArea M a) 1 = Real.sqrt (M ^ 2 - a ^ 2) ∧
      bekensteinHawkingEntropy (sphericalHorizonArea R1) 1 <
        bekensteinHawkingEntropy (sphericalHorizonArea R2) 1 := by
  have harea := kerr_horizon_area_bounds M a hM.le hsub.le
  have harea_pos : 0 < kerrHorizonArea M a := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpos : 0 < 8 * Real.pi * M ^ 2 := by positivity
    linarith [harea.1]
  refine ⟨harea.1, bekenstein_hawking_entropy_pos _ 1 harea_pos one_pos,
    hawking_temperature_kerr_pos M a hM hsub,
    kerr_hawking_temperature_entropy_product M a hM hsub.le,
    cosmic_horizon_entropy_monotone_radius R1 R2 1 hR1 hlt one_pos⟩

#print axioms kerr_horizon_area_bounds
#print axioms bekenstein_hawking_entropy_pos
#print axioms kerr_entropy_schwarzschild_exact
#print axioms kerr_entropy_extremal_exact
#print axioms hawking_temperature_kerr_pos
#print axioms bekenstein_hawking_entropy_monotone_area
#print axioms bekenstein_hawking_entropy_antitone_lPl
#print axioms hawking_temperature_schwarzschild_exact
#print axioms hawking_temperature_extremal_vanishes
#print axioms kerr_entropy_scale_quadratic_mass
#print axioms holographic_entropy_bound_monotone
#print axioms bekenstein_universal_bound_pos
#print axioms bekenstein_bound_schwarzschild_saturation
#print axioms kerr_hawking_temperature_entropy_product
#print axioms cosmic_horizon_entropy_monotone_radius
#print axioms bekenstein_hawking_entropy_nonneg
#print axioms bekenstein_bound_scale_radial
#print axioms spherical_horizon_entropy_scale_quadratic
#print axioms kerr_entropy_extremal_half_schwarzschild
#print axioms bekenstein_hawking_holographic_canonical_closure

end UHFT.BekensteinHawkingHolographicEntropy20
