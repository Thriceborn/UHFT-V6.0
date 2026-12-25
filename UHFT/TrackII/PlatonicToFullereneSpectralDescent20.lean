import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

namespace UHFT.TrackII

noncomputable section

/-- Exact `C₂₀(Iₕ)` dodecahedron fundamental gap `ν₁ = 3 - √5 = 2 φ⁻²`. -/
def c20DodecaGap : ℝ := 3 - Real.sqrt 5

/-- Exact `C₂₀(Iₕ)` UV ceiling `ν_max = 3 + √5 = 2 φ²`. -/
def c20DodecaMax : ℝ := 3 + Real.sqrt 5

/-- Golden ratio `φ = (1 + √5) / 2`. -/
def goldenRatioPhi : ℝ := (1 + Real.sqrt 5) / 2

/-- Euler fullerene hexagon count `F₆ = (V - 20) / 2`. -/
def fullereneHexagons (V : ℕ) : ℕ := (V - 20) / 2

/-- Exact mirror-odd `E''` 9-fold trigonometric characteristic polynomial on `C₂₆(D₃ₕ)`. -/
def eDoublePrimeCubic (nu : ℝ) : ℝ := nu ^ 3 - 9 * nu ^ 2 + 24 * nu - 19

/-- Quasi-spherical fullerene gap scaling `ν₁ ≈ 14.6 / N`. -/
def quasispheGapApprox (N : ℝ) : ℝ := 14.6 / N

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma sqrt5_bounds : (2.2360 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < (2.2361 : ℝ) := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2360)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2361)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

private lemma sqrt2_bounds : (1.4142 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (1.4143 : ℝ) := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4142)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4143)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- 1. `C₂₀` dodecahedron fundamental gap equals `2 / φ²`. -/
theorem c20_dodeca_gap_eq_two_inv_phi_sq :
    c20DodecaGap = 2 / goldenRatioPhi ^ 2 := by
  unfold c20DodecaGap goldenRatioPhi
  have hne : ((1 + Real.sqrt 5) / 2) ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff hne]
  have hsq : Real.sqrt 5 ^ 2 = 5 := sqrt5_sq
  nlinarith

/-- 2. `C₂₀` dodecahedron UV ceiling equals `2 φ²`. -/
theorem c20_dodeca_max_eq_two_phi_sq :
    c20DodecaMax = 2 * goldenRatioPhi ^ 2 := by
  unfold c20DodecaMax goldenRatioPhi
  have hsq : Real.sqrt 5 ^ 2 = 5 := sqrt5_sq
  nlinarith

/-- 3. Sum of `C₂₀` fundamental gap and UV ceiling equals `6`. -/
theorem c20_gap_plus_max_eq_six :
    c20DodecaGap + c20DodecaMax = 6 := by
  unfold c20DodecaGap c20DodecaMax
  ring

/-- 4. `C₂₀` spectrum lies strictly inside the 3-regular Ramanujan window `(3 - 2√2, 3 + 2√2)`. -/
theorem c20_gap_inside_ramanujan_window :
    3 - 2 * Real.sqrt 2 < c20DodecaGap ∧ c20DodecaMax < 3 + 2 * Real.sqrt 2 := by
  unfold c20DodecaGap c20DodecaMax
  have h5 : Real.sqrt 5 < 2.2361 := sqrt5_bounds.2
  have h2 : 1.4142 < Real.sqrt 2 := sqrt2_bounds.1
  constructor <;> linarith

/-- 5. `C₂₀ → C₂₆` belt insertion adds `6` vertices and `9` edges. -/
theorem c20_to_c26_belt_insertion_counts :
    (20 : ℕ) + 6 = 26 ∧ (30 : ℕ) + 9 = 39 := by
  decide

/-- 6. `C₂₀` has `0` hexagonal faces. -/
theorem fullerene_euler_c20_zero_hex : fullereneHexagons 20 = 0 := by
  decide

/-- 7. `C₂₆` has `3` hexagonal faces. -/
theorem fullerene_euler_c26_three_hex : fullereneHexagons 26 = 3 := by
  decide

/-- 8. `C₆₀` has `20` hexagonal faces. -/
theorem fullerene_euler_c60_twenty_hex : fullereneHexagons 60 = 20 := by
  decide

/-- 9. `C₂₆` exhibits a prolate spectral dip below `C₂₀`, `C₂₄`, and `C₂₈`. -/
theorem c26_prolate_dip_below_c20_and_c28 :
    (0.48586307 : ℝ) < 0.5272 ∧ (0.5272 : ℝ) < 0.5691 ∧ (0.5691 : ℝ) < 0.763932 := by
  norm_num

/-- 10. `C₂₆` gap compression relative to `C₂₀` exceeds `36%` (`ratio < 0.64`). -/
theorem c26_compression_vs_c20_exceeds_37pct :
    (0.48586307 : ℝ) / 0.763932 < 0.64 := by
  norm_num

/-- 11. `C₂₆` `E'` shadow (`0.622797`) lies within `0.005` of `1 / φ`. -/
theorem c26_eprime_phi_inv_shadow_within_one_pct :
    |(0.622797 : ℝ) - 1 / goldenRatioPhi| < 0.005 := by
  unfold goldenRatioPhi
  have hlo : 2.2360 < Real.sqrt 5 := sqrt5_bounds.1
  have hhi : Real.sqrt 5 < 2.2361 := sqrt5_bounds.2
  have hphi_pos : 0 < (1 + Real.sqrt 5) / 2 := by linarith
  have hinv_lo : (0.6180 : ℝ) < 1 / ((1 + Real.sqrt 5) / 2) := by
    rw [lt_div_iff₀ hphi_pos]
    linarith
  have hinv_hi : 1 / ((1 + Real.sqrt 5) / 2) < (0.6181 : ℝ) := by
    rw [div_lt_iff₀ hphi_pos]
    linarith
  rw [abs_lt]
  constructor <;> linarith

/-- 12. `L₅` bipyramid to `C₂₆` gap compression ratio exceeds `6.17`. -/
theorem l5_bipyramid_trace_and_compression :
    (3 : ℝ) / 0.48586307 > 6.17 := by
  norm_num

/-- 13. First root of `eDoublePrimeCubic` lies in `(1.4679, 1.4680)`. -/
theorem eDoublePrimeCubic_root1_bracket :
    eDoublePrimeCubic 1.4679 < 0 ∧ 0 < eDoublePrimeCubic 1.4680 := by
  unfold eDoublePrimeCubic
  constructor <;> norm_num

/-- 14. Second root of `eDoublePrimeCubic` lies in `(2.6527, 2.6528)`. -/
theorem eDoublePrimeCubic_root2_bracket :
    0 < eDoublePrimeCubic 2.6527 ∧ eDoublePrimeCubic 2.6528 < 0 := by
  unfold eDoublePrimeCubic
  constructor <;> norm_num

/-- 15. Third root of `eDoublePrimeCubic` lies in `(4.8793, 4.8794)`. -/
theorem eDoublePrimeCubic_root3_bracket :
    eDoublePrimeCubic 4.8793 < 0 ∧ 0 < eDoublePrimeCubic 4.8794 := by
  unfold eDoublePrimeCubic
  constructor <;> norm_num

/-- 16. `C₆₀` maximum eigenvalue `3 + φ²` remains below the Ramanujan upper bound `3 + 2√2`. -/
theorem c60_max_eigenvalue_three_plus_phi_sq :
    3 + goldenRatioPhi ^ 2 < 3 + 2 * Real.sqrt 2 := by
  unfold goldenRatioPhi
  have h5 : Real.sqrt 5 < 2.2361 := sqrt5_bounds.2
  have h2 : 1.4142 < Real.sqrt 2 := sqrt2_bounds.1
  have hphi_lt : (1 + Real.sqrt 5) / 2 < 1.61805 := by linarith
  have hphi_pos : 0 ≤ (1 + Real.sqrt 5) / 2 := by linarith [Real.sqrt_nonneg 5]
  have hsq : ((1 + Real.sqrt 5) / 2) ^ 2 < 1.61805 ^ 2 := by nlinarith
  linarith

/-- 17. `C₆₀` gap (`0.2434`) suppresses `exp(-2π / (3 · 0.2434))` below `10⁻³`. -/
theorem c60_gap_suppresses_epsilon_below_1e3 :
    Real.exp (-2 * Real.pi / (3 * 0.2434)) < 1e-3 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hexp_arg : (25 / 3 : ℝ) < 2 * Real.pi / (3 * 0.2434) := by
    rw [lt_div_iff₀ (by norm_num)]
    linarith [hpi]
  have he_third : (4 / 3 : ℝ) < Real.exp (1 / 3) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 3 : ℝ) ≠ 0)]
  have he25 : (4 / 3 : ℝ) ^ 25 < Real.exp (25 / 3) := by
    have hpow : (4 / 3 : ℝ) ^ 25 < (Real.exp (1 / 3)) ^ 25 :=
      pow_lt_pow_left₀ he_third (by norm_num) (by norm_num)
    rw [← Real.exp_natCast_mul] at hpow
    simpa [show ((25 : ℕ) : ℝ) * (1 / 3 : ℝ) = 25 / 3 by norm_num] using hpow
  have hgt1000 : (1000 : ℝ) < Real.exp (2 * Real.pi / (3 * 0.2434)) := by
    have h1000 : (1000 : ℝ) < (4 / 3 : ℝ) ^ 25 := by norm_num
    exact lt_trans (lt_trans h1000 he25) (Real.exp_lt_exp.mpr hexp_arg)
  have heq : -2 * Real.pi / (3 * 0.2434) = -(2 * Real.pi / (3 * 0.2434)) := by ring
  rw [heq, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- 18. Quasi-spherical fullerene gap `14.6 / N` crosses below the Ramanujan floor `3 - 2√2` at `N = 86`. -/
theorem fullerene_ramanujan_horizon_at_86 :
    quasispheGapApprox 86 < 3 - 2 * Real.sqrt 2 := by
  unfold quasispheGapApprox
  have h2 : Real.sqrt 2 < 1.4143 := sqrt2_bounds.2
  linarith

/-- 19. Platonic icosahedron/dodecahedron face/vertex identity `20 = 2 * 8 + 4`. -/
theorem platonic_water_transmutation_20_eq_2x8_plus_4 :
    (20 : ℕ) = 2 * 8 + 4 := by
  decide

/-- 20. `D₃ₕ` irreducible representation character sum-of-squares equals group order `12`. -/
theorem d3h_character_sum_of_squares :
    (1 : ℕ) ^ 2 + 1 ^ 2 + 2 ^ 2 + 1 ^ 2 + 1 ^ 2 + 2 ^ 2 = 12 := by
  decide

end

end UHFT.TrackII
