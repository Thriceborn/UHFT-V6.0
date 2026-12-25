import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# UHFT Domino Batch 9: Generalized Weinberg Sum Rules, MCHM5 Shifts & EW Hierarchy Bracket
Grounds External Literature Dossier 2 & Section 8.3:
1. 1st Weinberg sum rule `∑ c_i y_i^2 = 0` annihilates quadratic Higgs UV divergence `Lambda_UV^2`.
2. 2nd Weinberg sum rule `∑ c_i M_i^2 y_i^2 = 0` annihilates logarithmic Higgs divergence.
3. Exact `MCHM5` coupling hierarchy `0 < kappa_f < kappa_V < 1` and `kappa_V - kappa_f = xi / sqrt(1 - xi)`
   for `0 < xi < 1/2`.
4. Electroweak hierarchy bracket `eps^8 < v / M_* < eps^7` (`n_eff ∈ (7, 8)`) at `v = 246.22 GeV`.
-/

namespace UHFT.WeinbergSumRulesTwinTop

/-- 1st generalized Weinberg sum rule: if `∑ c_i y_i^2 = 0` across top-partner states,
    the quadratic Higgs self-energy divergence `Lambda_UV^2 * ∑ c_i y_i^2` vanishes identically. -/
theorem first_weinberg_sum_rule_quadratic_cancel {k : ℕ}
    (c y_sq : Fin k → ℝ) (Lambda_UV : ℝ)
    (h_wsr1 : (∑ i : Fin k, c i * y_sq i) = 0) :
    Lambda_UV ^ 2 * (∑ i : Fin k, c i * y_sq i) = 0 := by
  rw [h_wsr1, mul_zero]

/-- 2nd generalized Weinberg sum rule: if `∑ c_i M_i^2 y_i^2 = 0`, the logarithmic
    Coleman–Weinberg divergence coefficient vanishes identically for any log factor `L_log`. -/
theorem second_weinberg_sum_rule_log_cancel {k : ℕ}
    (c M_sq y_sq : Fin k → ℝ) (L_log : ℝ)
    (h_wsr2 : (∑ i : Fin k, c i * M_sq i * y_sq i) = 0) :
    L_log * (∑ i : Fin k, c i * M_sq i * y_sq i) = 0 := by
  rw [h_wsr2, mul_zero]

/-- Exact `MCHM5` Higgs coupling hierarchy: for `0 < xi < 1/2`,
    `kappa_V = sqrt(1 - xi)` and `kappa_f = (1 - 2*xi) / sqrt(1 - xi)` satisfy
    `0 < kappa_f < kappa_V < 1` and `kappa_V - kappa_f = xi / sqrt(1 - xi)`. -/
theorem mchm5_higgs_coupling_hierarchy (xi : ℝ) (h0 : 0 < xi) (h12 : xi < 1 / 2) :
    let s := Real.sqrt (1 - xi)
    let kV := s
    let kf := (1 - 2 * xi) / s
    0 < kf ∧ kf < kV ∧ kV < 1 ∧ kV - kf = xi / s := by
  intro s kV kf
  have h1x : 0 < 1 - xi := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1x
  have hs_sq : s ^ 2 = 1 - xi := Real.sq_sqrt h1x.le
  have h12x : 0 < 1 - 2 * xi := by linarith
  refine ⟨div_pos h12x hs_pos, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hs_pos]
    have hsq : s * s = s ^ 2 := by ring
    rw [hsq, hs_sq]
    linarith
  · change Real.sqrt (1 - xi) < 1
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  · change s - (1 - 2 * xi) / s = xi / s
    have hne : s ≠ 0 := hs_pos.ne'
    field_simp [hne]
    rw [hs_sq]
    ring

/-- At `v = 246.22 GeV`, `M_* = 3.2689e16 GeV`, and `eps = 0.013425`, the electroweak-to-GUT
    ratio `v / M_*` sits strictly between `eps^8` and `eps^7` (`n_eff ∈ (7, 8)`). -/
theorem ew_hierarchy_eps_power_bracket :
    let eps : ℝ := 0.013425
    let v_ew : ℝ := 246.22
    let M_star : ℝ := 3.2689e16
    eps ^ 8 < v_ew / M_star ∧ v_ew / M_star < eps ^ 7 := by
  intro eps v_ew M_star
  dsimp only [eps, v_ew, M_star]
  norm_num

#print axioms first_weinberg_sum_rule_quadratic_cancel
#print axioms second_weinberg_sum_rule_log_cancel
#print axioms mchm5_higgs_coupling_hierarchy
#print axioms ew_hierarchy_eps_power_bracket

end UHFT.WeinbergSumRulesTwinTop
