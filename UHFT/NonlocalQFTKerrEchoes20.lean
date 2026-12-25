import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace UHFT.NonlocalQFTKerrEchoes20

noncomputable def nonlocalFormFactor (k2 M_star : ℝ) : ℝ :=
  Real.exp (-k2 / (M_star ^ 2))

noncomputable def gevreyTerm (C Lambda_curv : ℝ) (k : ℕ) : ℝ :=
  C ^ k * (Nat.factorial k : ℝ) * Lambda_curv ^ (2 * k)

noncomputable def kerrEchoDelay (M r_plus r_minus eps : ℝ) : ℝ :=
  -(4 * M * r_plus / (r_plus - r_minus)) * Real.log (eps / (2 * M))

-- 1. Euclidean nonlocal form factor exp(-k^2 / M_*^2) is strictly positive and <= 1 for k2 >= 0
theorem nonlocal_form_factor_unit_bounded (k2 M_star : ℝ) (hk : 0 ≤ k2) :
    0 < nonlocalFormFactor k2 M_star ∧ nonlocalFormFactor k2 M_star ≤ 1 := by
  unfold nonlocalFormFactor
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  rw [neg_div, neg_nonpos]
  exact div_nonneg hk (sq_nonneg M_star)

-- 2. Euclidean nonlocal form factor is strictly decreasing as momentum-squared k2 increases
theorem nonlocal_form_factor_antitone (k1 k2 M_star : ℝ)
    (hM : M_star ≠ 0) (hlt : k1 < k2) :
    nonlocalFormFactor k2 M_star < nonlocalFormFactor k1 M_star := by
  unfold nonlocalFormFactor
  rw [Real.exp_lt_exp]
  have hM2 : 0 < M_star ^ 2 := sq_pos_of_ne_zero hM
  exact div_lt_div_of_pos_right (by linarith) hM2

-- 3. Multiplicative composition of nonlocal form factors at fixed scale M_*
theorem nonlocal_form_factor_mul (k1 k2 M_star : ℝ) :
    nonlocalFormFactor k1 M_star * nonlocalFormFactor k2 M_star =
      nonlocalFormFactor (k1 + k2) M_star := by
  unfold nonlocalFormFactor
  rw [← Real.exp_add]
  congr 1
  ring

-- 4. Gevrey-1 curvature term satisfies exact step recurrence (k+1) * C * Lambda^2 * G(k) = G(k+1)
theorem gevrey_term_step_recurrence (C Lambda_curv : ℝ) (k : ℕ) :
    gevreyTerm C Lambda_curv (k + 1) =
      ((k : ℝ) + 1) * C * Lambda_curv ^ 2 * gevreyTerm C Lambda_curv k := by
  unfold gevreyTerm
  rw [Nat.factorial_succ, pow_succ, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
  push_cast
  ring

-- 5. Kerr near-horizon echo delay increases strictly as the cutoff eps > 0 shrinks toward the horizon
theorem kerr_echo_delay_increases_closer_to_horizon (M r_plus r_minus eps1 eps2 : ℝ)
    (hM : 0 < M) (hrp : 0 < r_plus) (hrm : r_minus < r_plus)
    (heps1 : 0 < eps1) (hlt : eps1 < eps2) :
    kerrEchoDelay M r_plus r_minus eps2 < kerrEchoDelay M r_plus r_minus eps1 := by
  unfold kerrEchoDelay
  have hpref : 0 < 4 * M * r_plus / (r_plus - r_minus) := div_pos (by positivity) (by linarith)
  have hratio1 : 0 < eps1 / (2 * M) := div_pos heps1 (by linarith)
  have hratio_lt : eps1 / (2 * M) < eps2 / (2 * M) := div_lt_div_of_pos_right hlt (by linarith)
  have hlog_lt : Real.log (eps1 / (2 * M)) < Real.log (eps2 / (2 * M)) :=
    Real.log_lt_log hratio1 hratio_lt
  nlinarith

-- 6. Infrared limit (k2 = 0) of the nonlocal form factor recovers unity exactly
theorem nonlocal_form_factor_origin_one (M_star : ℝ) :
    nonlocalFormFactor 0 M_star = 1 := by
  unfold nonlocalFormFactor
  simp

-- 7. Difference in Kerr echo delay between two horizon cutoffs depends only on their log ratio
theorem kerr_echo_delay_log_ratio (M r_plus r_minus eps1 eps2 : ℝ)
    (hM : 0 < M) (heps1 : 0 < eps1) (heps2 : 0 < eps2) :
    kerrEchoDelay M r_plus r_minus eps1 - kerrEchoDelay M r_plus r_minus eps2 =
      (4 * M * r_plus / (r_plus - r_minus)) * Real.log (eps2 / eps1) := by
  unfold kerrEchoDelay
  have h1 : eps1 / (2 * M) ≠ 0 := (div_pos heps1 (by linarith)).ne'
  have h2 : eps2 / (2 * M) ≠ 0 := (div_pos heps2 (by linarith)).ne'
  have hdiv : eps2 / eps1 = (eps2 / (2 * M)) / (eps1 / (2 * M)) := by
    field_simp [hM.ne', heps1.ne', heps2.ne']
  rw [hdiv, Real.log_div h2 h1]
  ring

-- 8. Subsequent Kerr echo amplitudes decay monotonically for 0 <= R_BH < 1
theorem kerr_multi_echo_amplitude_decay (R_BH : ℝ) (n : ℕ)
    (h0 : 0 ≤ R_BH) (h1 : R_BH < 1) :
    R_BH ^ (n + 1) ≤ R_BH ^ n := by
  rw [pow_succ]
  have hpow : 0 ≤ R_BH ^ n := pow_nonneg h0 n
  nlinarith

-- 9. Gevrey-1 curvature term is non-negative for C >= 0 and Lambda_curv >= 0
theorem gevrey_term_nonneg (C Lambda_curv : ℝ) (k : ℕ)
    (hC : 0 ≤ C) (hL : 0 ≤ Lambda_curv) :
    0 ≤ gevreyTerm C Lambda_curv k := by
  unfold gevreyTerm
  positivity

-- 10. GW250114 echo spacing (0.10124 s) gives comb frequency 1 / 0.10124 in (9.87, 9.89) Hz
theorem gw250114_echo_time_to_frequency_reciprocal :
    let dt_sec : ℝ := 0.10124
    let f_echo : ℝ := 1 / dt_sec
    (9.87 : ℝ) < f_echo ∧ f_echo < 9.89 ∧ dt_sec * f_echo = 1 := by
  intro dt_sec f_echo
  dsimp only [f_echo, dt_sec]
  norm_num

-- 11. Nonlocal form factor exp(-k^2 / M_*^2) is strictly positive for all real k2, M_star
theorem nonlocal_form_factor_positive_everywhere (k2 M_star : ℝ) :
    0 < nonlocalFormFactor k2 M_star := by
  unfold nonlocalFormFactor
  exact Real.exp_pos _

-- 12. At fixed k2 > 0, a smaller nonlocality scale M1 < M2 yields stronger UV suppression
theorem nonlocal_uv_suppression_monotone_scale (k2 M1 M2 : ℝ)
    (hk : 0 < k2) (hM1 : 0 < M1) (hlt : M1 < M2) :
    nonlocalFormFactor k2 M1 < nonlocalFormFactor k2 M2 := by
  unfold nonlocalFormFactor
  rw [Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
  have hM1_sq : 0 < M1 ^ 2 := sq_pos_of_pos hM1
  have hM_sq_lt : M1 ^ 2 < M2 ^ 2 := by nlinarith
  exact div_lt_div_of_pos_left hk hM1_sq hM_sq_lt

-- 13. Exact Gevrey-1 Duhamel factorial cancellation: k! / (k+1)! = 1 / (k + 1)
theorem gevrey_duhamel_ratio_exact (k : ℕ) :
    (Nat.factorial k : ℝ) / (Nat.factorial (k + 1) : ℝ) = 1 / ((k : ℝ) + 1) := by
  have hfact_ne : (Nat.factorial k : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  have hkp1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  field_simp [hfact_ne, hkp1_ne]

-- 14. Near-horizon transmissivity Gamma = 1 - R_BH^2 is non-negative and sums with R_BH^2 to 1
theorem kerr_echo_transmissivity_complement (R_BH : ℝ) (hR : |R_BH| ≤ 1) :
    0 ≤ 1 - R_BH ^ 2 ∧ (1 - R_BH ^ 2) + R_BH ^ 2 = 1 := by
  have h_lo : -1 ≤ R_BH := (abs_le.mp hR).1
  have h_hi : R_BH ≤ 1 := (abs_le.mp hR).2
  refine ⟨?_, by ring⟩
  nlinarith

-- 15. GW250114 reflectivity bound |R_s| < 0.059 implies R_s^2 < 0.0035 and transmissivity > 0.9965
theorem gw250114_reflectivity_energy_bound (R_s : ℝ) (hR : |R_s| < 0.059) :
    R_s ^ 2 < 0.0035 ∧ 0.9965 < 1 - R_s ^ 2 := by
  have h_lo : -0.059 < R_s := (abs_lt.mp hR).1
  have h_hi : R_s < 0.059 := (abs_lt.mp hR).2
  have hsq : R_s ^ 2 < 0.0035 := by nlinarith
  exact ⟨hsq, by linarith⟩

-- 16. Simultaneous rescaling k2 -> c^2 * k2 and M_* -> c * M_* leaves the form factor invariant
theorem nonlocal_form_factor_scale_invariance (k2 M_star c : ℝ) (hc : c ≠ 0) :
    nonlocalFormFactor (c ^ 2 * k2) (c * M_star) = nonlocalFormFactor k2 M_star := by
  unfold nonlocalFormFactor
  by_cases hM : M_star = 0
  · subst hM
    simp
  · congr 1
    field_simp [hc, hM]

-- 17. Every Gevrey-1 curvature term is strictly positive for C > 0 and Lambda_curv > 0
theorem gevrey_term_pos (C Lambda_curv : ℝ) (k : ℕ)
    (hC : 0 < C) (hL : 0 < Lambda_curv) :
    0 < gevreyTerm C Lambda_curv k := by
  unfold gevreyTerm
  have hfact : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  positivity

-- 18. Below the Gevrey-1 convergence threshold ((k + 1) * C * Lambda_curv^2 < 1), terms strictly contract
theorem gevrey_duhamel_contraction_threshold (C Lambda_curv : ℝ) (k : ℕ)
    (hC : 0 < C) (hL : 0 < Lambda_curv)
    (hthresh : ((k : ℝ) + 1) * C * Lambda_curv ^ 2 < 1) :
    gevreyTerm C Lambda_curv (k + 1) < gevreyTerm C Lambda_curv k := by
  rw [gevrey_term_step_recurrence]
  have hg : 0 < gevreyTerm C Lambda_curv k := gevrey_term_pos C Lambda_curv k hC hL
  nlinarith

-- 19. Kerr near-horizon echo delay is strictly positive for any sub-horizon cutoff 0 < eps < 2M
theorem kerr_horizon_log_delay_pos (M r_plus r_minus eps : ℝ)
    (hM : 0 < M) (hrp : 0 < r_plus) (hrm : r_minus < r_plus)
    (heps_pos : 0 < eps) (heps_lt : eps < 2 * M) :
    0 < kerrEchoDelay M r_plus r_minus eps := by
  unfold kerrEchoDelay
  have hpref : 0 < 4 * M * r_plus / (r_plus - r_minus) := div_pos (by positivity) (by linarith)
  have hratio_lt : eps / (2 * M) < 1 := (div_lt_one (by linarith)).mpr heps_lt
  have hlog_neg : Real.log (eps / (2 * M)) < 0 := Real.log_neg (div_pos heps_pos (by linarith)) hratio_lt
  nlinarith

-- 20. Exact flux conservation across the first two transmitted Kerr echoes and remaining cavity energy
theorem kerr_two_echo_energy_conservation (R_BH : ℝ) :
    (1 - R_BH ^ 2) + (1 - R_BH ^ 2) * R_BH ^ 2 + R_BH ^ 4 = 1 := by
  ring

#print axioms nonlocal_form_factor_unit_bounded
#print axioms nonlocal_form_factor_antitone
#print axioms nonlocal_form_factor_mul
#print axioms gevrey_term_step_recurrence
#print axioms kerr_echo_delay_increases_closer_to_horizon
#print axioms nonlocal_form_factor_origin_one
#print axioms kerr_echo_delay_log_ratio
#print axioms kerr_multi_echo_amplitude_decay
#print axioms gevrey_term_nonneg
#print axioms gw250114_echo_time_to_frequency_reciprocal
#print axioms nonlocal_form_factor_positive_everywhere
#print axioms nonlocal_uv_suppression_monotone_scale
#print axioms gevrey_duhamel_ratio_exact
#print axioms kerr_echo_transmissivity_complement
#print axioms gw250114_reflectivity_energy_bound
#print axioms nonlocal_form_factor_scale_invariance
#print axioms gevrey_term_pos
#print axioms gevrey_duhamel_contraction_threshold
#print axioms kerr_horizon_log_delay_pos
#print axioms kerr_two_echo_energy_conservation

end UHFT.NonlocalQFTKerrEchoes20
