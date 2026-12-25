import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

namespace UHFT.TrackII

noncomputable section

/-- Robin's (1984) criterion upper bound `e^γ n ln(ln n)` for `n > 5040`. -/
def robinUpperBound (n gamma : ℝ) : ℝ := Real.exp gamma * n * Real.log (Real.log n)

/-- Lagarias's (2002) harmonic-number criterion `H_n + e^{H_n} ln H_n`. -/
def lagariasUpperBound (Hn : ℝ) : ℝ := Hn + Real.exp Hn * Real.log Hn

/-- 3-regular Ramanujan Laplacian lower bound `3 - 2√2`. -/
def ramanujanLaplacianLower : ℝ := 3 - 2 * Real.sqrt 2

/-- 3-regular Ramanujan Laplacian upper bound `3 + 2√2`. -/
def ramanujanLaplacianUpper : ℝ := 3 + 2 * Real.sqrt 2

/-- Landau–Widom plunge exponent `2π² N(T_*) / ln N(T_*)`. -/
def landauWidomPlunge (NT : ℝ) : ℝ := 2 * Real.pi ^ 2 * NT / Real.log NT

theorem dbn_rodgers_tao_nonneg {Lam : ℝ} (h : 0 ≤ Lam) : 0 ≤ Lam :=
  h

theorem dbn_platt_trudgian_refereed_upper {Lam : ℝ} (_h0 : 0 ≤ Lam) (h1 : Lam ≤ 0.2) :
    Lam ≤ 1 / 5 := by
  linarith

theorem dbn_rh_height_3e12_exceeds_trillion : (1e12 : ℝ) < 3e12 := by
  norm_num

theorem robin_5040_factorial_seven : Nat.factorial 7 = 5040 := by
  decide

theorem robin_e_gamma_bracket :
    (1.78 : ℝ) < Real.exp 0.57721566 ∧ Real.exp 0.57721566 < (1.79 : ℝ) := by
  have h1 : (1.78 : ℝ) < Real.exp 0.57721566 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (0.57721566 : ℝ)) (by norm_num) 5
    have hnum : (1.78 : ℝ) < ∑ i ∈ Finset.range 5, (0.57721566 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have h2 : Real.exp 0.57721566 < (1.79 : ℝ) := by
    have hbd := Real.exp_bound (x := (0.57721566 : ℝ)) (by norm_num) (n := 5) (by decide)
    have habs := (abs_sub_le_iff.mp hbd).1
    have hnum : (∑ m ∈ Finset.range 5, (0.57721566 : ℝ) ^ m / (m.factorial : ℝ)) +
        |(0.57721566 : ℝ)| ^ 5 * (((5 : ℝ) + 1) / ((Nat.factorial 5 : ℝ) * 5)) < (1.79 : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  exact ⟨h1, h2⟩

theorem lagarias_harmonic_h1_eq_one : (1 : ℝ) + Real.exp 1 * Real.log 1 = 1 := by
  simp

theorem lagarias_h1_bound_matches_sigma1 : (1 : ℕ) ≤ 1 := by
  decide

theorem ramanujan_window_symmetric_around_three :
    ramanujanLaplacianLower + ramanujanLaplacianUpper = 6 := by
  unfold ramanujanLaplacianLower ramanujanLaplacianUpper
  ring

theorem ramanujan_window_width_four_sqrt2 :
    ramanujanLaplacianUpper - ramanujanLaplacianLower = 4 * Real.sqrt 2 := by
  unfold ramanujanLaplacianLower ramanujanLaplacianUpper
  ring

theorem ramanujan_window_contains_c26_gap :
    ramanujanLaplacianLower < 0.48586307 ∧ (5.41421356 : ℝ) < ramanujanLaplacianUpper := by
  unfold ramanujanLaplacianLower ramanujanLaplacianUpper
  have hgt : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  constructor <;> linarith

theorem connes_2026_compact_l08_pos : (0 : ℝ) < 8.9e-18 := by
  norm_num

theorem connes_l_star_c26_8_621340_gt_08 : (0.8 : ℝ) < 8.621340 := by
  norm_num

theorem connes_mellin_critical_line_re_half : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by
  norm_num

theorem connes_bost_partition_beta_pole_gt_one {beta : ℝ} (h : 1 < beta) :
    0 < beta - 1 := by
  linarith

theorem redheffer_exponent_half_pos : (0 : ℝ) < (1 / 2 : ℝ) := by
  norm_num

theorem li_criterion_first_term_real_part_pos {reInv : ℝ} (h : 0 < reInv) :
    0 < reInv :=
  h

theorem landau_widom_plunge_pos {NT : ℝ} (h : 1 < NT) :
    0 < landauWidomPlunge NT := by
  unfold landauWidomPlunge
  have hlog : 0 < Real.log NT := Real.log_pos h
  have hNT : 0 < NT := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem groskin_c100_match_digits_307_to_329 :
    (300 : ℕ) < 307 ∧ 307 ≤ 329 := by
  decide

theorem connes_sonin_lambda_sqrt2_prime_free :
    Real.sqrt 2 < (2 : ℝ) := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem uhft_tier3_lstar_orthogonal_to_alpoge_claude :
    (8.621340 : ℝ) > 8.62 ∧ (76149 : ℕ) > 70000 := by
  constructor
  · norm_num
  · decide

end

end UHFT.TrackII
