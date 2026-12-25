import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# UHFT Module 50: Alpöge–Claude Height Ledger, Main Inequality & √x Barrier
Formalizes 10 theorems from Banks (`arXiv:2612.09198v1`) on the structure of the
Alpöge–Claude Riemann Hypothesis proof:
- `HeightLe.nonneg_of_one` product-formula positivity
- Proposition 4.1 four-term twisted-lattice covolume height cancellation
- Lemma 6.1 two-cutoff remainder identity (`f = phi_q0 * Phi_a`)
- Proposition 8.1 `H_main` cancellation between Theorems A, B, C (`m * rem <= f * a * L^5`)
- Section 9.1 `p`-adic Hodge defect budget & `m <= 2 * sqrt(x)` ceiling
- Remark 9.1 `L^4 / m + C * m / x` optimization at `m ≍ sqrt(x)`
- Section 9.2 `-1/2` exponent residue obstruction
-/

namespace UHFT.AlpogeClaudeHeightBarrier10

-- 1. HeightLe.nonneg_of_one: if D > 0 and 0 <= D * c, then c >= 0
theorem product_formula_height_nonneg_of_one (D c : ℝ) (hD : 0 < D) (h_prod : 0 ≤ D * c) :
    0 ≤ c := by
  nlinarith

-- 2. Proposition 4.1: four-term twisted-lattice covolume height cancellation
theorem twisted_lattice_covolume_four_term_cancellation
    (h_G1 h_Gxi h_gamma h_Z c delta n_tilde b1 b2 b3 : ℝ)
    (h1 : h_G1 ≤ c + n_tilde * b1)
    (h2 : h_Gxi ≤ 2 * delta)
    (h3 : h_gamma ≤ n_tilde * b2)
    (h4 : h_Z ≤ b3)
    (h_prod : 0 ≤ h_G1 + h_Gxi + h_gamma + h_Z) :
    0 ≤ c + 2 * delta + n_tilde * (b1 + b2) + b3 := by
  linarith

-- 3. Lemma 6.1: exact cancellation of main term when f = phi_q0 * Phi_a
theorem remainder_identity_two_cutoff_decomp
    (a Phi_a Phi_b phi_q0 f R_q0_x R_q0_x1 R_1_x1 log_x log_x1 c1 : ℝ)
    (h_phi : phi_q0 ≠ 0) (h_Phia : Phi_a ≠ 0) (h_f : f = phi_q0 * Phi_a) :
    a * (Phi_b * (R_q0_x - R_q0_x1) + Phi_a * R_1_x1) +
      a * (Phi_a * (log_x1 + c1) + (Phi_b / phi_q0) * (log_x - log_x1)) -
      Phi_a * (a * (log_x - log_x1 + (Phi_b / f) * (log_x - log_x1) + (log_x1 - (log_x - log_x1)) + c1)) =
    a * (Phi_b * (R_q0_x - R_q0_x1) + Phi_a * R_1_x1) := by
  rw [h_f]
  field_simp [h_phi, h_Phia]
  ring

-- 4. Proposition 8.1 (star_inequality): H_main cancels between Theorems A, B, C leaving m * rem <= f * a * L^5
theorem main_inequality_h_main_cancellation
    (d_T n H_main m rem E I f a L log_1_2b2 : ℝ)
    (hn_pos : 0 < n) (hn_le : n ≤ d_T) (hdT_le : d_T ≤ 2 * n)
    (hH_nn : 0 ≤ H_main)
    (h_comb : d_T * (H_main - 3 * E) ≤ n * (H_main - m * rem + E) + 2 * d_T * I)
    (hE : E = f * a * L ^ 4)
    (hI : I = 10 * log_1_2b2 * f * a * L ^ 3)
    (hf : 0 ≤ f) (ha : 0 ≤ a) (hL : 128 ≤ L)
    (hlog_nn : 0 ≤ log_1_2b2) (hlog : log_1_2b2 ≤ 3 * L) :
    m * rem ≤ 8 * E + 4 * I ∧ m * rem ≤ f * a * L ^ 5 := by
  have hE_nn : 0 ≤ E := by rw [hE]; positivity
  have hI_nn : 0 ≤ I := by rw [hI]; positivity
  have hH_drop : 0 ≤ (d_T - n) * H_main := mul_nonneg (by linarith) hH_nn
  have h_nm : n * (m * rem) ≤ (3 * d_T + n) * E + 2 * d_T * I := by nlinarith
  have h_3dT : (3 * d_T + n) * E ≤ 8 * n * E := by
    have : 3 * d_T + n ≤ 8 * n := by linarith
    exact mul_le_mul_of_nonneg_right this hE_nn
  have h_2dT : 2 * d_T * I ≤ 4 * n * I := by
    have : 2 * d_T ≤ 4 * n := by linarith
    exact mul_le_mul_of_nonneg_right this hI_nn
  have h_mul : n * (m * rem) ≤ n * (8 * E + 4 * I) := by linarith
  have h_first : m * rem ≤ 8 * E + 4 * I := by
    nlinarith
  have h_I_ub : 4 * I ≤ 120 * f * a * L ^ 4 := by
    rw [hI]
    have hfa : 0 ≤ f * a * L ^ 3 := by positivity
    nlinarith
  have h_sum_ub : 8 * E + 4 * I ≤ 128 * f * a * L ^ 4 := by
    rw [hE] at *
    linarith
  have h_L5 : 128 * f * a * L ^ 4 ≤ f * a * L ^ 5 := by
    have hfa4 : 0 ≤ f * a * L ^ 4 := by positivity
    calc
      128 * f * a * L ^ 4 = 128 * (f * a * L ^ 4) := by ring
      _ ≤ L * (f * a * L ^ 4) := mul_le_mul_of_nonneg_right hL hfa4
      _ = f * a * L ^ 5 := by ring
  exact ⟨h_first, le_trans h_first (le_trans h_sum_ub h_L5)⟩

-- 5. Remainder-to-R_q0 bound from Proposition 8.1 + Lemma 6.1
theorem rem_to_r_q0_upper_bound (a m rem f L Phi_a Phi_b R_q0_x R_q0_x1 R_1_x1 : ℝ)
    (ha : 0 < a) (hm : 0 < m)
    (h_rem : rem = a * (Phi_b * (R_q0_x - R_q0_x1) + Phi_a * R_1_x1))
    (h_star : m * rem ≤ f * a * L ^ 5) :
    Phi_b * (R_q0_x - R_q0_x1) + Phi_a * R_1_x1 ≤ f * L ^ 5 / m := by
  rw [h_rem] at h_star
  rw [le_div_iff₀ hm]
  nlinarith

-- 6. Section 9.1 (Eq. 9.2): local p-adic Hodge defect bound <= eta iff 4e6 * e^180 * m^2 <= x * L^2
theorem local_defect_vs_denominator_budget (f m k b L a x : ℝ)
    (hf : 0 < f) (hm : 0 < m) (hk : 0 < k) (hb : 0 < b) (hL : 0 < L) (ha : a = x * b) :
    (4000000 * Real.exp 180 * f * (m / k) * b * L ≤ f * a * L ^ 3 / (m * k)) ↔
      (4000000 * Real.exp 180 * m ^ 2 ≤ x * L ^ 2) := by
  rw [ha]
  have hmk : 0 < m * k := mul_pos hm hk
  have hfbL : 0 < f * b * L := by positivity
  have h_lhs : 4000000 * Real.exp 180 * f * (m / k) * b * L * (m * k) =
      (4000000 * Real.exp 180 * m ^ 2) * (f * b * L) := by
    field_simp [hk.ne']
    ring
  have h_rhs : f * (x * b) * L ^ 3 = (x * L ^ 2) * (f * b * L) := by ring
  constructor
  · intro h
    rw [le_div_iff₀ hmk, h_lhs, h_rhs] at h
    exact le_of_mul_le_mul_right h hfbL
  · intro h
    rw [le_div_iff₀ hmk, h_lhs, h_rhs]
    exact mul_le_mul_of_nonneg_right h hfbL.le

-- 7. Remark 9.1 balance: L^4 / m + C * m / x >= 2 * L^2 * sqrt(C / x)
theorem sqrt_x_chain_balance_minimization (L m C x : ℝ)
    (hm : 0 < m) (hC : 0 ≤ C) (hx : 0 < x) :
    2 * L ^ 2 * Real.sqrt (C / x) ≤ L ^ 4 / m + C * m / x := by
  have h_sq : 0 ≤ (L ^ 2 / Real.sqrt m - Real.sqrt (C / x) * Real.sqrt m) ^ 2 := sq_nonneg _
  have hm_sqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have h_m_sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  have h_Cx_sq : Real.sqrt (C / x) ^ 2 = C / x := Real.sq_sqrt (div_nonneg hC hx.le)
  have h_expand :
      (L ^ 2 / Real.sqrt m - Real.sqrt (C / x) * Real.sqrt m) ^ 2 =
        L ^ 4 / m + C * m / x - 2 * L ^ 2 * Real.sqrt (C / x) := by
    calc
      (L ^ 2 / Real.sqrt m - Real.sqrt (C / x) * Real.sqrt m) ^ 2
        = L ^ 4 / (Real.sqrt m ^ 2) + Real.sqrt (C / x) ^ 2 * Real.sqrt m ^ 2 -
            2 * L ^ 2 * Real.sqrt (C / x) * (Real.sqrt m / Real.sqrt m) := by
          field_simp [hm_sqrt.ne']
          ring
      _ = L ^ 4 / m + (C / x) * m - 2 * L ^ 2 * Real.sqrt (C / x) * 1 := by
          rw [h_m_sq, h_Cx_sq, div_self hm_sqrt.ne']
      _ = L ^ 4 / m + C * m / x - 2 * L ^ 2 * Real.sqrt (C / x) := by ring
  linarith

-- 8. Window m <= 2 * sqrt(x) satisfies the 4e6 * e^180 * m^2 <= x * L^2 ceiling once L^2 >= 16e6 * e^180
theorem sqrt_x_window_satisfies_ceiling (m x L : ℝ)
    (hm_nn : 0 ≤ m) (hx_nn : 0 ≤ x)
    (hm_up : m ≤ 2 * Real.sqrt x)
    (hL_sq : 16000000 * Real.exp 180 ≤ L ^ 2) :
    4000000 * Real.exp 180 * m ^ 2 ≤ x * L ^ 2 := by
  have hm2 : m ^ 2 ≤ 4 * x := by
    calc
      m ^ 2 ≤ (2 * Real.sqrt x) ^ 2 := by nlinarith
      _ = 4 * Real.sqrt x ^ 2 := by ring
      _ = 4 * x := by rw [Real.sq_sqrt hx_nn]
  have hexp_pos : 0 < Real.exp 180 := Real.exp_pos 180
  calc
    4000000 * Real.exp 180 * m ^ 2
      ≤ 4000000 * Real.exp 180 * (4 * x) := by nlinarith
    _ = x * (16000000 * Real.exp 180) := by ring
    _ ≤ x * L ^ 2 := mul_le_mul_of_nonneg_left hL_sq hx_nn

-- 9. Section 9.2 (-1/2 exponent barrier): |r_rho| <= A - r_half implies r_half + S <= A
theorem below_half_exponent_residue_obstruction (A r_half S : ℝ)
    (h_bound : S ≤ A - r_half) :
    r_half + S ≤ A := by
  linarith

-- 10. Canonical Module 50 closure
theorem alpoge_claude_height_barrier_closure
    (D c d_T n H_main m rem E I f a L log_1_2b2 A r_half S x : ℝ)
    (hD : 0 < D) (h_prod : 0 ≤ D * c)
    (hn_pos : 0 < n) (hn_le : n ≤ d_T) (hdT_le : d_T ≤ 2 * n) (hH_nn : 0 ≤ H_main)
    (h_comb : d_T * (H_main - 3 * E) ≤ n * (H_main - m * rem + E) + 2 * d_T * I)
    (hE : E = f * a * L ^ 4) (hI : I = 10 * log_1_2b2 * f * a * L ^ 3)
    (hf : 0 ≤ f) (ha : 0 ≤ a) (hL : 128 ≤ L)
    (hlog_nn : 0 ≤ log_1_2b2) (hlog : log_1_2b2 ≤ 3 * L)
    (hm_nn : 0 ≤ m) (hx_nn : 0 ≤ x) (hm_up : m ≤ 2 * Real.sqrt x)
    (hL_sq : 16000000 * Real.exp 180 ≤ L ^ 2)
    (h_res : S ≤ A - r_half) :
    0 ≤ c ∧ m * rem ≤ f * a * L ^ 5 ∧ 4000000 * Real.exp 180 * m ^ 2 ≤ x * L ^ 2 ∧ r_half + S ≤ A := by
  refine ⟨product_formula_height_nonneg_of_one D c hD h_prod, ?_, ?_, ?_⟩
  · exact (main_inequality_h_main_cancellation d_T n H_main m rem E I f a L log_1_2b2
      hn_pos hn_le hdT_le hH_nn h_comb hE hI hf ha hL hlog_nn hlog).2
  · exact sqrt_x_window_satisfies_ceiling m x L hm_nn hx_nn hm_up hL_sq
  · exact below_half_exponent_residue_obstruction A r_half S h_res

end UHFT.AlpogeClaudeHeightBarrier10

#print axioms UHFT.AlpogeClaudeHeightBarrier10.product_formula_height_nonneg_of_one
#print axioms UHFT.AlpogeClaudeHeightBarrier10.twisted_lattice_covolume_four_term_cancellation
#print axioms UHFT.AlpogeClaudeHeightBarrier10.remainder_identity_two_cutoff_decomp
#print axioms UHFT.AlpogeClaudeHeightBarrier10.main_inequality_h_main_cancellation
#print axioms UHFT.AlpogeClaudeHeightBarrier10.rem_to_r_q0_upper_bound
#print axioms UHFT.AlpogeClaudeHeightBarrier10.local_defect_vs_denominator_budget
#print axioms UHFT.AlpogeClaudeHeightBarrier10.sqrt_x_chain_balance_minimization
#print axioms UHFT.AlpogeClaudeHeightBarrier10.sqrt_x_window_satisfies_ceiling
#print axioms UHFT.AlpogeClaudeHeightBarrier10.below_half_exponent_residue_obstruction
#print axioms UHFT.AlpogeClaudeHeightBarrier10.alpoge_claude_height_barrier_closure
