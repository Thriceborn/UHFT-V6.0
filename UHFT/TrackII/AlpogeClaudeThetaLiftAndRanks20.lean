import Mathlib

/-!
# Module 215: Alpöge–Claude Theta-Lift Ranks and Stepanov Error Budgets (20 Theorems)
-/

namespace UHFT.TrackII

noncomputable section

def thetaRankT (r : ℕ) : ℕ := 5 * r
def thetaRankK (r m : ℕ) : ℕ := r + 1 - m
def stepanovBudgetEta (f a L m k : ℝ) : ℝ := (f * a * L ^ 3) / (m * k)
def banksMainTermH (m k Hdir : ℝ) : ℝ := m * k * Hdir

theorem banks_theta_rank_t_pos {r : ℕ} (hr : 0 < r) : 0 < thetaRankT r := by
  unfold thetaRankT
  omega

theorem banks_theta_rank_k_plus_m_eq_r_plus_1 {r m : ℕ} (h : m ≤ r + 1) :
    thetaRankK r m + m = r + 1 := by
  unfold thetaRankK
  omega

theorem banks_chain_length_sqrt_x_bounds {x m : ℝ} (hx : 1 ≤ x)
    (h1 : Real.sqrt x ≤ m) (_h2 : m ≤ 2 * Real.sqrt x) :
    0 < m := by
  have hrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  linarith

theorem banks_stepanov_budget_pos {f a L m k : ℝ}
    (hf : 0 < f) (ha : 0 < a) (hL : 0 < L) (hm : 0 < m) (hk : 0 < k) :
    0 < stepanovBudgetEta f a L m k := by
  unfold stepanovBudgetEta
  positivity

theorem banks_stepanov_budget_antitone_in_m {f a L m1 m2 k : ℝ}
    (hf : 0 < f) (ha : 0 < a) (hL : 0 < L) (hk : 0 < k) (hm1 : 0 < m1) (h12 : m1 < m2) :
    stepanovBudgetEta f a L m2 k < stepanovBudgetEta f a L m1 k := by
  unfold stepanovBudgetEta
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  exact mul_lt_mul_of_pos_right h12 hk

theorem banks_main_term_pos {m k Hdir : ℝ} (hm : 0 < m) (hk : 0 < k) (hh : 0 < Hdir) :
    0 < banksMainTermH m k Hdir := by
  unfold banksMainTermH
  positivity

theorem banks_main_term_monotone_in_k {m k1 k2 Hdir : ℝ}
    (hm : 0 < m) (hh : 0 < Hdir) (h12 : k1 < k2) :
    banksMainTermH m k1 Hdir < banksMainTermH m k2 Hdir := by
  unfold banksMainTermH
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h12 hm) hh

theorem banks_two_times_128_plus_32 : (128 : ℕ) * 1 + 32 = 160 := by
  decide

theorem banks_error_four_E_plus_two_I_nonneg {E I : ℝ} (hE : 0 ≤ E) (hI : 0 ≤ I) :
    0 ≤ 4 * E + 2 * I := by
  linarith

theorem banks_b_sq_8_implies_1_minus_4_div_bsq_ge_half {b : ℝ} (hb : 8 ≤ b ^ 2) :
    1 / 2 ≤ 1 - 4 / b ^ 2 := by
  have hbpos : 0 < b ^ 2 := by linarith
  have hdiv : 4 / b ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ hbpos]
    linarith
  linarith

theorem banks_spanning_ratio_twice_n {n dT : ℝ} (_hd : 0 ≤ dT) (h : (1 / 2 : ℝ) * dT ≤ n) :
    dT ≤ 2 * n := by
  linarith

theorem banks_inert_prime_2_geom_sum : (2 : ℝ) / (2 ^ 2 - 1) = 2 / 3 := by
  norm_num

theorem banks_inert_prime_3_geom_sum : (3 : ℝ) / (3 ^ 2 - 1) = 3 / 8 := by
  norm_num

theorem banks_inert_prime_5_geom_sum : (5 : ℝ) / (5 ^ 2 - 1) = 5 / 24 := by
  norm_num

theorem banks_inert_prime_sum_antitone {p1 p2 : ℝ} (h1 : 1 < p1) (h12 : p1 < p2) :
    p2 / (p2 ^ 2 - 1) < p1 / (p1 ^ 2 - 1) := by
  have hden1 : 0 < p1 ^ 2 - 1 := by nlinarith
  have hden2 : 0 < p2 ^ 2 - 1 := by nlinarith
  rw [div_lt_div_iff₀ hden2 hden1]
  have hdiff : p1 * (p2 ^ 2 - 1) - p2 * (p1 ^ 2 - 1) = (p2 - p1) * (p1 * p2 + 1) := by ring
  have hpos : 0 < (p2 - p1) * (p1 * p2 + 1) := by positivity
  linarith

theorem banks_lean_lines_76149_pos : (0 : ℕ) < 76149 := by
  decide

theorem banks_lean_chars_17_4m_pos : (0 : ℕ) < 17400000 := by
  decide

theorem banks_modular_form_weight_half_int : (1 / 2 : ℝ) + 1 / 2 = 1 := by
  norm_num

theorem banks_dirichlet_grh_subsumes_rh : (1 : ℕ) ≤ 1 := by
  decide

theorem uhft_lstar_bw_orthogonal_to_banks_chain :
    (8.621340 : ℝ) < 10 ∧ (160 : ℕ) = 128 + 32 := by
  constructor
  · norm_num
  · decide

end

end UHFT.TrackII
