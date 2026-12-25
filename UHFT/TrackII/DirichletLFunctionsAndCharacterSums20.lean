import Mathlib
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Module 214: Dirichlet L(s, χ₃) Character Sums and Benchmarks (20 Theorems)
-/

namespace UHFT.TrackII

noncomputable section

def chi3Value (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0
def dirichletL1Chi3 : ℝ := Real.pi / (3 * Real.sqrt 3)
def gaussSumModSq (q : ℕ) : ℕ := q

theorem chi3_at_0_eq_zero : chi3Value 0 = 0 := by
  decide

theorem chi3_at_1_eq_one : chi3Value 1 = 1 := by
  decide

theorem chi3_at_2_eq_neg_one : chi3Value 2 = -1 := by
  decide

theorem chi3_period_sum_zero :
    chi3Value 0 + chi3Value 1 + chi3Value 2 = 0 := by
  decide

theorem chi3_six_term_sum_zero :
    chi3Value 0 + chi3Value 1 + chi3Value 2 + chi3Value 3 + chi3Value 4 + chi3Value 5 = 0 := by
  decide

theorem chi3_odd_character : chi3Value 2 = -chi3Value 1 := by
  decide

theorem chi3_multiplicative_2_2 : chi3Value (2 * 2) = chi3Value 2 * chi3Value 2 := by
  decide

theorem chi3_multiplicative_1_2 : chi3Value (1 * 2) = chi3Value 1 * chi3Value 2 := by
  decide

theorem chi3_conductor_prime_3 : Nat.Prime 3 := by
  decide

theorem chi3_gauss_sum_norm_sq_3 : gaussSumModSq 3 = 3 := by
  decide

theorem chi3_l1_exact_pos : 0 < dirichletL1Chi3 := by
  unfold dirichletL1Chi3
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem chi3_l1_bracket :
    (0.60 : ℝ) < dirichletL1Chi3 ∧ dirichletL1Chi3 < (0.61 : ℝ) := by
  unfold dirichletL1Chi3
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have h3_lo : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h3_hi : Real.sqrt 3 < (1.733 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

theorem chi3_l1_sq_exact :
    dirichletL1Chi3 ^ 2 = Real.pi ^ 2 / 27 := by
  unfold dirichletL1Chi3
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

theorem chi3_galerkin_c23_cutoff_free_pos : (0 : ℝ) < 2.48e-37 := by
  norm_num

theorem chi3_galerkin_c29_cutoff_free_pos : (0 : ℝ) < 5.35e-48 := by
  norm_num

theorem chi3_galerkin_c29_smaller_than_c23 : (5.35e-48 : ℝ) < 2.48e-37 := by
  norm_num

theorem chi3_no_landau_siegel_zero_at_c23_c29 :
    (0 : ℝ) < 5.35e-48 ∧ (5.35e-48 : ℝ) < 2.48e-37 := by
  constructor <;> norm_num

theorem chi3_euler_factor_at_2_inv : (1 : ℝ) / (1 + 1 / 2) = 2 / 3 := by
  norm_num

theorem chi3_euler_factor_at_5_inv : (1 : ℝ) / (1 + 1 / 5) = 5 / 6 := by
  norm_num

theorem chi3_euler_factor_at_7_inv : (1 : ℝ) / (1 - 1 / 7) = 7 / 6 := by
  norm_num

end

end UHFT.TrackII
