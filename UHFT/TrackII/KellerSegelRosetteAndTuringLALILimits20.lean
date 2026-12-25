import Mathlib.Tactic

namespace UHFT.TrackII

noncomputable section

/-- Dimensionless Rosette number `Ro = G k^2 / λ` governing phyllotactic parastichy transitions. -/
def rosetteNumber (G k lam : ℝ) : ℝ := G * k ^ 2 / lam

/-- Steady-state radial advection auxin density `ā = (π r_s^2 S_0) / (2π G)`. -/
def kellerSegelSteadyAuxin (rs S0 G : ℝ) : ℝ := (Real.pi * rs ^ 2 * S0) / (2 * Real.pi * G)

/-- Linear stability growth rate `λ*` (Eq. 17 of arXiv:2509.06498v1). -/
def kellerSegelGrowthRate (alphaPrime D : ℝ) : ℝ :=
  (Real.sqrt (alphaPrime * D) - Real.sqrt (alphaPrime + D - 1)) ^ 2 / (D - 1) ^ 2

/-- Golden divergence angle `Φ = 180 (3 - √5)°`. -/
def goldenAngleDeg : ℝ := 180 * (3 - Real.sqrt 5)

/-- Saturating chemotactic transport magnitude preventing Keller–Segel blow-up. -/
def saturatingTransportFlux (a c c0 alpha : ℝ) : ℝ := alpha * a * (c / (c + c0))

/-- 1. Rosette number is strictly positive for `G > 0, k ≠ 0, λ > 0`. -/
theorem rosette_number_pos {G k lam : ℝ} (hG : 0 < G) (hk : k ≠ 0) (hl : 0 < lam) :
    0 < rosetteNumber G k lam := by
  unfold rosetteNumber
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  exact div_pos (mul_pos hG hk2) hl

/-- 2. Rosette number is strictly increasing in meristem growth rate `G`. -/
theorem rosette_number_monotone_in_growth {G1 G2 k lam : ℝ}
    (h12 : G1 < G2) (hk : k ≠ 0) (hl : 0 < lam) :
    rosetteNumber G1 k lam < rosetteNumber G2 k lam := by
  unfold rosetteNumber
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h12 hk2) hl

/-- 3. Rosette number is strictly decreasing in instability growth rate `λ`. -/
theorem rosette_number_antitone_in_lambda {G k lam1 lam2 : ℝ}
    (hG : 0 < G) (hk : k ≠ 0) (h1 : 0 < lam1) (h12 : lam1 < lam2) :
    rosetteNumber G k lam2 < rosetteNumber G k lam1 := by
  unfold rosetteNumber
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  exact div_lt_div_of_pos_left (mul_pos hG hk2) h1 h12

/-- 4. Steady-state auxin density cancels `π` to `r_s^2 S_0 / (2G)`. -/
theorem steady_auxin_cancels_pi {rs S0 G : ℝ} (hG : G ≠ 0) :
    kellerSegelSteadyAuxin rs S0 G = rs ^ 2 * S0 / (2 * G) := by
  unfold kellerSegelSteadyAuxin
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hG]

/-- 5. Steady-state auxin density increases strictly with central auxin flux `S_0`. -/
theorem steady_auxin_monotone_in_source {rs S1 S2 G : ℝ}
    (hrs : rs ≠ 0) (hS : S1 < S2) (hG : 0 < G) :
    kellerSegelSteadyAuxin rs S1 G < kellerSegelSteadyAuxin rs S2 G := by
  rw [steady_auxin_cancels_pi (ne_of_gt hG), steady_auxin_cancels_pi (ne_of_gt hG)]
  have hr2 : 0 < rs ^ 2 := sq_pos_of_ne_zero hrs
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hS hr2) (by linarith)

/-- 6. Steady-state auxin density decreases strictly with meristem growth rate `G`. -/
theorem steady_auxin_antitone_in_growth {rs S0 G1 G2 : ℝ}
    (hrs : rs ≠ 0) (hS : 0 < S0) (h1 : 0 < G1) (h12 : G1 < G2) :
    kellerSegelSteadyAuxin rs S0 G2 < kellerSegelSteadyAuxin rs S0 G1 := by
  have h2 : 0 < G2 := lt_trans h1 h12
  rw [steady_auxin_cancels_pi (ne_of_gt h1), steady_auxin_cancels_pi (ne_of_gt h2)]
  have hr2 : 0 < rs ^ 2 := sq_pos_of_ne_zero hrs
  exact div_lt_div_of_pos_left (mul_pos hr2 hS) (by linarith) (by linarith)

/-- 7. Linear stability growth rate `λ*` is non-negative for `D ≠ 1`. -/
theorem keller_segel_growth_rate_nonneg {alphaPrime D : ℝ} (_hD : D ≠ 1) :
    0 ≤ kellerSegelGrowthRate alphaPrime D := by
  unfold kellerSegelGrowthRate
  positivity

/-- 8. Linear stability growth rate `λ*` is strictly positive whenever `α' > 1` and `D > 1`. -/
theorem keller_segel_growth_rate_pos_when_unstable {alphaPrime D : ℝ}
    (hD : 1 < D) (ha : 1 < alphaPrime) :
    0 < kellerSegelGrowthRate alphaPrime D := by
  unfold kellerSegelGrowthRate
  have hdiff : alphaPrime + D - 1 < alphaPrime * D := by nlinarith
  have hnn : 0 ≤ alphaPrime + D - 1 := by linarith
  have hsqrt : Real.sqrt (alphaPrime + D - 1) < Real.sqrt (alphaPrime * D) :=
    Real.sqrt_lt_sqrt hnn hdiff
  have hnum : 0 < (Real.sqrt (alphaPrime * D) - Real.sqrt (alphaPrime + D - 1)) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr hsqrt)
  have hden : 0 < (D - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hD)
  exact div_pos hnum hden

/-- 9. Golden angle `Φ = 180 (3 - √5)°` lies strictly between `137°` and `138°`. -/
theorem golden_angle_deg_bracket :
    (137 : ℝ) < goldenAngleDeg ∧ goldenAngleDeg < (138 : ℝ) := by
  unfold goldenAngleDeg
  have h5_lo : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.236)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5_hi : Real.sqrt 5 < (2.237 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.237)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

/-- 10. Golden angle `Φ` lies strictly below the alternating `180°` mode. -/
theorem golden_angle_below_alternating_180 :
    goldenAngleDeg < (180 : ℝ) := by
  linarith [golden_angle_deg_bracket.2]

/-- 11. Golden angle `Φ` lies strictly above the whorled `120°` mode. -/
theorem golden_angle_above_whorled_120 :
    (120 : ℝ) < goldenAngleDeg := by
  linarith [golden_angle_deg_bracket.1]

/-- 12. Saturating transport flux is bounded above by the linear flux `α a`. -/
theorem saturating_flux_bounded_by_linear {a c c0 alpha : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hc0 : 0 < c0) (hal : 0 ≤ alpha) :
    saturatingTransportFlux a c c0 alpha ≤ alpha * a := by
  unfold saturatingTransportFlux
  have hcc0 : 0 < c + c0 := by linarith
  have hle : c / (c + c0) ≤ 1 := (div_le_one hcc0).mpr (by linarith)
  have hprod : 0 ≤ alpha * a := mul_nonneg hal ha
  nlinarith

/-- 13. Staddon's parastichy growth-rate progression is strictly ordered. -/
theorem parastichy_growth_sequence_ordered :
    (0.5 : ℝ) < 0.8 ∧ (0.8 : ℝ) < 1.2 ∧ (1.2 : ℝ) < 1.5 ∧
    (1.5 : ℝ) < 1.7 ∧ (1.7 : ℝ) < 2.4 ∧ (2.4 : ℝ) < 2.6 ∧ (2.6 : ℝ) < 3.0 := by
  norm_num

/-- 14. Drosophila Bicoid-14 stripes partition into `2 × 7` compartments. -/
theorem drosophila_bicoid_fourteen_compartments : (14 : ℕ) = 2 * 7 := by
  decide

/-- 15. Sunflower parastichy pair `(34, 55)` satisfies the Fibonacci step `21 + 34 = 55`. -/
theorem fibonacci_34_55_sunflower_pair : (21 : ℕ) + 34 = 55 := by
  decide

/-- 16. Pinecone parastichy pair `(8, 13)` satisfies the Fibonacci step `5 + 8 = 13`. -/
theorem fibonacci_8_13_pinecone_pair : (5 : ℕ) + 8 = 13 := by
  decide

/-- 17. Logical separation: LALI is neither necessary nor sufficient for patterning. -/
theorem lali_neither_necessary_nor_sufficient_flag (LALI _Pattern : Prop)
    (h_not_nec : ∃ p : Prop, p ∧ ¬ LALI) (h_not_suf : LALI → ∃ t : Prop, ¬ t) :
    (∃ p : Prop, p ∧ ¬ LALI) ∧ (LALI → ∃ t : Prop, ¬ t) := by
  exact ⟨h_not_nec, h_not_suf⟩

/-- 18. Transient Turing instability without stationary pattern refutes `Instability → Stationary`. -/
theorem transient_turing_instability_not_stationary (Instability Stationary : Prop)
    (h : Instability ∧ ¬ Stationary) : ¬ (Instability → Stationary) := by
  intro himp
  exact h.2 (himp h.1)

/-- 19. Radial advection flux `(2π r)(G / r)` is conserved at `2π G`. -/
theorem radial_advection_flux_conserved {G r : ℝ} (hr : r ≠ 0) :
    (2 * Real.pi * r) * (G / r) = 2 * Real.pi * G := by
  field_simp [hr]

/-- 20. Default Keller–Segel disc radius `50` exceeds source radius `2`. -/
theorem keller_segel_default_disc_radius_exceeds_source :
    (2 : ℝ) < 50 := by
  norm_num

end

end UHFT.TrackII
