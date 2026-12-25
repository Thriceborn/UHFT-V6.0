import Mathlib.Tactic

namespace UHFT.TrackII

noncomputable section

/-- Golden ratio `φ = (1 + √5) / 2`. -/
def phiCambui : ℝ := (1 + Real.sqrt 5) / 2

/-- Simplified Fibonacci scaling exponent `b_simp(n) = (n - 1) / n`. -/
def cambuiSimplifiedExp (n : ℝ) : ℝ := (n - 1) / n

/-- Refined logarithmic Fibonacci scaling exponent `b_ref(n)`. -/
def cambuiRefinedExp (n : ℝ) : ℝ :=
  ((n - 1) * Real.log phiCambui - Real.log (Real.sqrt 5)) /
  (n * Real.log phiCambui - Real.log (Real.sqrt 5))

/-- Empirical mammalian metabolic exponent lower bound. -/
def cambuiEmpiricalLo : ℝ := 0.686

/-- Empirical mammalian metabolic exponent upper bound. -/
def cambuiEmpiricalHi : ℝ := 0.870

/-- Mean refined exponent across 9 mammalian species (`⟨b_ref⟩ ≈ 0.784`). -/
def cambuiMeanRefined : ℝ := 0.784

/-- Mean simplified exponent (`⟨b_simp⟩ ≈ 0.845`). -/
def cambuiMeanSimplified : ℝ := 0.845

/-- Empirical allometric law spans `22` orders of magnitude (`10⁻¹⁴ g` to `10⁸ g`). -/
def allometricMassSpanOOM : ℕ := 22

/-- 1. `ln φ > 0` since `φ > 1`. -/
theorem cambui_log_phi_pos : 0 < Real.log phiCambui := by
  apply Real.log_pos
  unfold phiCambui
  have h1 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- 2. `ln √5 > 0` since `√5 > 1`. -/
theorem cambui_log_sqrt5_pos : 0 < Real.log (Real.sqrt 5) := by
  apply Real.log_pos
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- 3. Simplified Fibonacci exponent satisfies `b_simp(n) = 1 - 1 / n`. -/
theorem cambui_simplified_eq_one_minus_inv {n : ℝ} (hn : n ≠ 0) :
    cambuiSimplifiedExp n = 1 - 1 / n := by
  unfold cambuiSimplifiedExp
  field_simp [hn]

/-- 4. Simplified Fibonacci exponent stays strictly below isometry (`1`). -/
theorem cambui_simplified_lt_one {n : ℝ} (hn : 0 < n) :
    cambuiSimplifiedExp n < 1 := by
  rw [cambui_simplified_eq_one_minus_inv (ne_of_gt hn)]
  linarith [div_pos one_pos hn]

/-- 5. Simplified Fibonacci exponent is strictly increasing in stage `n`. -/
theorem cambui_simplified_monotone {n1 n2 : ℝ} (h1 : 0 < n1) (h12 : n1 < n2) :
    cambuiSimplifiedExp n1 < cambuiSimplifiedExp n2 := by
  have h2 : 0 < n2 := lt_trans h1 h12
  rw [cambui_simplified_eq_one_minus_inv (ne_of_gt h1),
      cambui_simplified_eq_one_minus_inv (ne_of_gt h2)]
  have hdiv : 1 / n2 < 1 / n1 := div_lt_div_of_pos_left one_pos h1 h12
  linarith

/-- 6. At stage `n = 4`, simplified Fibonacci exponent equals WBE `3/4`. -/
theorem cambui_simplified_at_four_eq_wbe :
    cambuiSimplifiedExp 4 = (3 / 4 : ℝ) := by
  norm_num [cambuiSimplifiedExp]

/-- 7. Refined Fibonacci exponent satisfies `b_ref(n) = 1 - ln φ / (n ln φ - ln √5)`. -/
theorem cambui_refined_eq_one_minus_gap {n : ℝ}
    (hden : n * Real.log phiCambui - Real.log (Real.sqrt 5) ≠ 0) :
    cambuiRefinedExp n = 1 - Real.log phiCambui / (n * Real.log phiCambui - Real.log (Real.sqrt 5)) := by
  unfold cambuiRefinedExp
  field_simp [hden]
  ring

/-- 8. Refined Fibonacci exponent stays strictly below isometry (`1`) for valid `n`. -/
theorem cambui_refined_lt_one {n : ℝ}
    (hden : 0 < n * Real.log phiCambui - Real.log (Real.sqrt 5)) :
    cambuiRefinedExp n < 1 := by
  rw [cambui_refined_eq_one_minus_gap (ne_of_gt hden)]
  linarith [div_pos cambui_log_phi_pos hden]

/-- 9. Refined Fibonacci exponent is strictly increasing in stage `n`. -/
theorem cambui_refined_monotone {n1 n2 : ℝ}
    (h1 : 0 < n1 * Real.log phiCambui - Real.log (Real.sqrt 5))
    (h12 : n1 < n2) :
    cambuiRefinedExp n1 < cambuiRefinedExp n2 := by
  have hphi : 0 < Real.log phiCambui := cambui_log_phi_pos
  have h2 : 0 < n2 * Real.log phiCambui - Real.log (Real.sqrt 5) := by nlinarith
  rw [cambui_refined_eq_one_minus_gap (ne_of_gt h1),
      cambui_refined_eq_one_minus_gap (ne_of_gt h2)]
  have hden_lt : n1 * Real.log phiCambui - Real.log (Real.sqrt 5) <
      n2 * Real.log phiCambui - Real.log (Real.sqrt 5) := by nlinarith
  have hdiv : Real.log phiCambui / (n2 * Real.log phiCambui - Real.log (Real.sqrt 5)) <
      Real.log phiCambui / (n1 * Real.log phiCambui - Real.log (Real.sqrt 5)) :=
    div_lt_div_of_pos_left hphi h1 hden_lt
  linarith

/-- 10. Refined Fibonacci exponent sits strictly below the simplified exponent. -/
theorem cambui_refined_lt_simplified {n : ℝ}
    (hn : 0 < n) (hden : 0 < n * Real.log phiCambui - Real.log (Real.sqrt 5)) :
    cambuiRefinedExp n < cambuiSimplifiedExp n := by
  rw [cambui_refined_eq_one_minus_gap (ne_of_gt hden),
      cambui_simplified_eq_one_minus_inv (ne_of_gt hn)]
  have hdiv : 1 / n < Real.log phiCambui / (n * Real.log phiCambui - Real.log (Real.sqrt 5)) := by
    rw [div_lt_div_iff₀ hn hden]
    have hs5 : 0 < Real.log (Real.sqrt 5) := cambui_log_sqrt5_pos
    linarith
  linarith

/-- 11. `√5 < φ³ = 2 + √5`, grounding the `n ≥ 4` positivity domain. -/
theorem cambui_sqrt5_lt_phi_cubed :
    Real.sqrt 5 < phiCambui ^ 3 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcub : phiCambui ^ 3 = 2 + Real.sqrt 5 := by
    unfold phiCambui
    have h3 : Real.sqrt 5 ^ 3 = Real.sqrt 5 * Real.sqrt 5 ^ 2 := by ring
    ring_nf
    rw [h3, h5]
    ring
  linarith

/-- 12. For all `n ≥ 4`, the logarithmic denominator `n ln φ - ln √5` is strictly positive. -/
theorem cambui_den_pos_for_n_ge_four {n : ℝ} (hn : 4 ≤ n) :
    0 < n * Real.log phiCambui - Real.log (Real.sqrt 5) := by
  have hphi_pos : 0 < phiCambui := by
    unfold phiCambui
    have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hlog_lt : Real.log (Real.sqrt 5) < Real.log (phiCambui ^ 3) :=
    Real.log_lt_log hs5_pos cambui_sqrt5_lt_phi_cubed
  rw [Real.log_pow] at hlog_lt
  push_cast at hlog_lt
  have hlphi : 0 < Real.log phiCambui := cambui_log_phi_pos
  nlinarith

/-- 13. Mammalian mean refined exponent `0.784` lies inside `[0.686, 0.870]`. -/
theorem cambui_mean_refined_in_empirical_band :
    cambuiEmpiricalLo ≤ cambuiMeanRefined ∧ cambuiMeanRefined ≤ cambuiEmpiricalHi := by
  norm_num [cambuiEmpiricalLo, cambuiMeanRefined, cambuiEmpiricalHi]

/-- 14. Mammalian mean simplified exponent `0.845` lies inside `[0.686, 0.870]`. -/
theorem cambui_mean_simplified_in_empirical_band :
    cambuiEmpiricalLo ≤ cambuiMeanSimplified ∧ cambuiMeanSimplified ≤ cambuiEmpiricalHi := by
  norm_num [cambuiEmpiricalLo, cambuiMeanSimplified, cambuiEmpiricalHi]

/-- 15. Mean refined exponent `0.784` is strictly below mean simplified exponent `0.845`. -/
theorem cambui_mean_refined_lt_simplified :
    cambuiMeanRefined < cambuiMeanSimplified := by
  norm_num [cambuiMeanRefined, cambuiMeanSimplified]

/-- 16. WBE Table I quarter-power cascade is strictly ordered. -/
theorem wbe_quarter_power_cascade_ordered :
    (-(3 / 4 : ℝ)) < -(1 / 4 : ℝ) ∧ -(1 / 4 : ℝ) < (1 / 12 : ℝ) ∧
    (1 / 12 : ℝ) < (1 / 6 : ℝ) ∧ (1 / 6 : ℝ) < (3 / 8 : ℝ) ∧
    (3 / 8 : ℝ) < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) < (11 / 12 : ℝ) ∧ (11 / 12 : ℝ) < (1 : ℝ) := by
  norm_num

/-- 17. Alveolar surface area exponent `1/6` is twice the alveolar radius exponent `1/12`. -/
theorem wbe_alveolar_surface_twice_radius_exp :
    (1 / 6 : ℝ) = 2 * (1 / 12 : ℝ) := by
  norm_num

/-- 18. Tracheal diameter exponent `3/8` is half the flow/metabolic exponent `3/4`. -/
theorem wbe_tracheal_diameter_half_flow_exp :
    (3 / 8 : ℝ) = (1 / 2 : ℝ) * (3 / 4 : ℝ) := by
  norm_num

/-- 19. Total lung surface (`11/12`) plus alveolar radius (`1/12`) sums to 1. -/
theorem wbe_lung_surface_plus_alveolar_radius_eq_one :
    (11 / 12 : ℝ) + (1 / 12 : ℝ) = 1 := by
  norm_num

/-- 20. Empirical allometric scaling spans `8 - (-14) = 22` orders of magnitude. -/
theorem allometric_22_orders_of_magnitude :
    (8 : ℤ) - (-14 : ℤ) = (allometricMassSpanOOM : ℤ) := by
  decide

end

end UHFT.TrackII
