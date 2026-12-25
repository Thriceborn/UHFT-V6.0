import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace UHFT.TwinTopMissingPartnerSequestering20

noncomputable def xiParam (v f : ℝ) : ℝ :=
  (v / f) ^ 2

noncomputable def kappaV (xi : ℝ) : ℝ :=
  Real.sqrt (1 - xi)

noncomputable def kappaF (xi : ℝ) : ℝ :=
  (1 - 2 * xi) / Real.sqrt (1 - xi)

noncomputable def weinbergSum1 (c1 c2 y1 y2 : ℝ) : ℝ :=
  c1 * y1 ^ 2 + c2 * y2 ^ 2

noncomputable def weinbergSum2 (c1 c2 M1 M2 y1 y2 : ℝ) : ℝ :=
  c1 * M1 ^ 2 * y1 ^ 2 + c2 * M2 ^ 2 * y2 ^ 2

noncomputable def leptoquarkMass (g_GUT v24 : ℝ) : ℝ :=
  Real.sqrt (5 / 12) * g_GUT * v24

noncomputable def instantonVacuumDensity (M_Pl alpha_inv : ℝ) : ℝ :=
  M_Pl ^ 4 * Real.exp (-2 * Real.pi * alpha_inv)

-- 1. MCHM5 / pNGB misalignment parameter xi = (v / f)^2 lies strictly in (0, 1)
--    whenever 0 < v < f
theorem xi_unit_interval (v f : ℝ) (hv : 0 < v) (hlt : v < f) :
    0 < xiParam v f ∧ xiParam v f < 1 := by
  unfold xiParam
  have hf : 0 < f := lt_trans hv hlt
  have h1 : 0 < v / f := div_pos hv hf
  have h2 : v / f < 1 := (div_lt_one hf).mpr hlt
  constructor
  · exact sq_pos_of_pos h1
  · nlinarith

-- 2. In MCHM5, the vector coupling modifier kappa_V = sqrt(1 - xi) is strictly positive
--    and strictly less than 1 for 0 < xi < 1 (universal suppression of hVV couplings)
theorem kappa_v_strict_suppression (xi : ℝ) (h0 : 0 < xi) (h1 : xi < 1) :
    0 < kappaV xi ∧ kappaV xi < 1 := by
  unfold kappaV
  have hpos : 0 < 1 - xi := sub_pos.mpr h1
  constructor
  · exact Real.sqrt_pos.mpr hpos
  · rw [Real.sqrt_lt' one_pos]
    linarith

-- 3. For 0 < xi < 1, the MCHM5 fermion coupling modifier kappa_F = (1 - 2*xi) / sqrt(1 - xi)
--    is strictly smaller than the vector coupling modifier kappa_V = sqrt(1 - xi),
--    with exact ratio kappa_F / kappa_V = (1 - 2*xi) / (1 - xi)
theorem kappa_f_lt_kappa_v (xi : ℝ) (h0 : 0 < xi) (h1 : xi < 1) :
    kappaF xi < kappaV xi ∧ kappaF xi / kappaV xi = (1 - 2 * xi) / (1 - xi) := by
  unfold kappaF kappaV
  have hpos : 0 < 1 - xi := sub_pos.mpr h1
  have hsq_pos : 0 < Real.sqrt (1 - xi) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (1 - xi) ^ 2 = 1 - xi := Real.sq_sqrt hpos.le
  constructor
  · rw [div_lt_iff₀ hsq_pos, ← sq, hsq]
    linarith
  · rw [div_div, ← sq, hsq]

-- 4. First and second Weinberg sum rules for a Z_3-twisted twin-top pair (c2 = -c1, y2 = y1):
--    the quadratic Yukawa sum vanishes identically while the mass-weighted sum equals
--    c1 * y1^2 * (M1^2 - M2^2)
theorem twin_top_weinberg_sum_rules (c1 c2 M1 M2 y1 y2 : ℝ)
    (hc : c2 = -c1) (hy : y2 = y1) :
    weinbergSum1 c1 c2 y1 y2 = 0 ∧
      weinbergSum2 c1 c2 M1 M2 y1 y2 = c1 * y1 ^ 2 * (M1 ^ 2 - M2 ^ 2) := by
  unfold weinbergSum1 weinbergSum2
  subst hc
  subst hy
  constructor <;> ring

-- 5. At the canonical UHFT v5.5 twin-top scale (v = 246.22 GeV, f = 2568.7 GeV),
--    xiParam v f lies below 0.01, keeping |delta h_VV| = 1 - kappa_V < 0.005 (0.5%)
--    and clearing the HL-LHC 1-sigma sensitivity bound (< 1.3%)
theorem uhft_twin_top_higgs_coupling_bounds :
    xiParam 246.22 2568.7 < 0.01 ∧
      0 < 1 - kappaV (xiParam 246.22 2568.7) ∧
      1 - kappaV (xiParam 246.22 2568.7) < 0.005 := by
  unfold xiParam kappaV
  have hxi : (246.22 / 2568.7 : ℝ) ^ 2 < 0.01 := by norm_num
  have h1 : Real.sqrt (1 - (246.22 / 2568.7 : ℝ) ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  have h2 : (0.995 : ℝ) < Real.sqrt (1 - (246.22 / 2568.7 : ℝ) ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨hxi, by linarith, by linarith⟩

#print axioms xi_unit_interval
#print axioms kappa_v_strict_suppression
#print axioms kappa_f_lt_kappa_v
#print axioms twin_top_weinberg_sum_rules
#print axioms uhft_twin_top_higgs_coupling_bounds

noncomputable def gutThresholdLift (alpha0_inv delta_thresh : ℝ) : ℝ :=
  alpha0_inv + delta_thresh

-- 6. Missing-Partner SU(5) threshold lift: for positive threshold correction delta_thresh > 0,
--    the inverse GUT coupling alpha_GUT^{-1} strictly increases (38.00 -> 44.0264),
--    strictly decreasing the unified gauge coupling alpha_GUT = 1 / alpha_GUT^{-1}
theorem missing_partner_gut_threshold_lift (alpha0_inv delta_thresh : ℝ)
    (h0 : 0 < alpha0_inv) (hdelta : 0 < delta_thresh) :
    alpha0_inv < gutThresholdLift alpha0_inv delta_thresh ∧
      1 / gutThresholdLift alpha0_inv delta_thresh < 1 / alpha0_inv := by
  unfold gutThresholdLift
  constructor
  · linarith
  · exact div_lt_div_of_pos_left one_pos h0 (by linarith)

-- 7. SU(5) leptoquark gauge boson mass M_X = sqrt(5/12) * g_GUT * v_24 is strictly positive
--    for positive unified coupling g_GUT > 0 and GUT VEV v_24 > 0
theorem leptoquark_mass_pos (g_GUT v24 : ℝ) (hg : 0 < g_GUT) (hv : 0 < v24) :
    0 < leptoquarkMass g_GUT v24 := by
  unfold leptoquarkMass
  have h512 : 0 < Real.sqrt (5 / 12) := Real.sqrt_pos.mpr (by norm_num)
  positivity

-- 8. Exact squared leptoquark mass formula: M_X^2 = (5 / 12) * g_GUT^2 * v_24^2
theorem leptoquark_mass_sq_exact (g_GUT v24 : ℝ) :
    leptoquarkMass g_GUT v24 ^ 2 = (5 / 12) * g_GUT ^ 2 * v24 ^ 2 := by
  unfold leptoquarkMass
  have hsq : Real.sqrt (5 / 12) ^ 2 = 5 / 12 := Real.sq_sqrt (by norm_num)
  calc (Real.sqrt (5 / 12) * g_GUT * v24) ^ 2
      = Real.sqrt (5 / 12) ^ 2 * g_GUT ^ 2 * v24 ^ 2 := by ring
    _ = (5 / 12) * g_GUT ^ 2 * v24 ^ 2 := by rw [hsq]

-- 9. GUT instanton vacuum energy density M_Pl^4 * exp(-2 * pi * alpha_GUT^{-1}) is strictly positive
--    for any positive Planck mass M_Pl > 0
theorem instanton_vacuum_density_pos (M_Pl alpha_inv : ℝ) (hM : 0 < M_Pl) :
    0 < instantonVacuumDensity M_Pl alpha_inv := by
  unfold instantonVacuumDensity
  exact mul_pos (pow_pos hM 4) (Real.exp_pos _)

-- 10. Raising alpha_GUT^{-1} (alpha1 < alpha2) exponentially suppresses the instanton
--     vacuum energy density for M_Pl > 0
theorem instanton_vacuum_density_antitone_alpha_inv (M_Pl alpha1 alpha2 : ℝ)
    (hM : 0 < M_Pl) (hlt : alpha1 < alpha2) :
    instantonVacuumDensity M_Pl alpha2 < instantonVacuumDensity M_Pl alpha1 := by
  unfold instantonVacuumDensity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : -2 * Real.pi * alpha2 < -2 * Real.pi * alpha1 := by nlinarith
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp) (pow_pos hM 4)

#print axioms missing_partner_gut_threshold_lift
#print axioms leptoquark_mass_pos
#print axioms leptoquark_mass_sq_exact
#print axioms instanton_vacuum_density_pos
#print axioms instanton_vacuum_density_antitone_alpha_inv

noncomputable def kaloperPadillaLambda (traceT : ℝ) : ℝ :=
  (1 / 4) * traceT

noncomputable def z3VacuumTrace (t0 t1 t2 : ℝ) : ℝ :=
  t0 + t1 + t2

noncomputable def protonDecayLifetimeProxy (M_X alpha_GUT m_p : ℝ) : ℝ :=
  M_X ^ 4 / (alpha_GUT ^ 2 * m_p ^ 5)

-- 11. Kaloper-Padilla unimodular IR trace lock: when the Z_3 vacuum trace cancels
--     (z3VacuumTrace t0 t1 t2 = 0), the effective cosmological constant vanishes identically
theorem kaloper_padilla_z3_trace_cancellation (t0 t1 t2 : ℝ)
    (h_cancel : z3VacuumTrace t0 t1 t2 = 0) :
    kaloperPadillaLambda (z3VacuumTrace t0 t1 t2) = 0 := by
  unfold kaloperPadillaLambda
  rw [h_cancel, mul_zero]

-- 12. Kaloper-Padilla IR trace lock is linear in the spacetime-averaged trace <T^mu_mu>
theorem kaloper_padilla_trace_linearity (c traceT : ℝ) :
    kaloperPadillaLambda (c * traceT) = c * kaloperPadillaLambda traceT := by
  unfold kaloperPadillaLambda
  ring

-- 13. Proton decay lifetime proxy tau_p = M_X^4 / (alpha_GUT^2 * m_p^5) is strictly positive
--     for positive leptoquark mass M_X > 0, GUT coupling alpha_GUT > 0, and proton mass m_p > 0
theorem proton_decay_lifetime_pos (M_X alpha_GUT m_p : ℝ)
    (hMX : 0 < M_X) (ha : 0 < alpha_GUT) (hmp : 0 < m_p) :
    0 < protonDecayLifetimeProxy M_X alpha_GUT m_p := by
  unfold protonDecayLifetimeProxy
  positivity

-- 14. Raising the leptoquark mass 0 < M_X1 < M_X2 strictly increases proton decay lifetime
--     for fixed alpha_GUT > 0 and m_p > 0
theorem proton_decay_lifetime_monotone_mx (M_X1 M_X2 alpha_GUT m_p : ℝ)
    (hMX1 : 0 < M_X1) (hlt : M_X1 < M_X2) (ha : 0 < alpha_GUT) (hmp : 0 < m_p) :
    protonDecayLifetimeProxy M_X1 alpha_GUT m_p < protonDecayLifetimeProxy M_X2 alpha_GUT m_p := by
  unfold protonDecayLifetimeProxy
  have hsq : M_X1 ^ 2 < M_X2 ^ 2 := by nlinarith
  have hsq_lt : (M_X1 ^ 2) ^ 2 < (M_X2 ^ 2) ^ 2 := by
    have hsq1 : 0 < M_X1 ^ 2 := sq_pos_of_pos hMX1
    nlinarith
  have hpow : M_X1 ^ 4 < M_X2 ^ 4 := by
    calc M_X1 ^ 4 = (M_X1 ^ 2) ^ 2 := by ring
      _ < (M_X2 ^ 2) ^ 2 := hsq_lt
      _ = M_X2 ^ 4 := by ring
  exact div_lt_div_of_pos_right hpow (by positivity)

-- 15. Lowering the unified coupling 0 < alpha2 < alpha1 strictly increases proton decay lifetime
--     for fixed M_X > 0 and m_p > 0 (Missing-Partner threshold lift extends proton stability)
theorem proton_decay_lifetime_antitone_alpha (M_X alpha1 alpha2 m_p : ℝ)
    (hMX : 0 < M_X) (ha2 : 0 < alpha2) (hlt : alpha2 < alpha1) (hmp : 0 < m_p) :
    protonDecayLifetimeProxy M_X alpha1 m_p < protonDecayLifetimeProxy M_X alpha2 m_p := by
  unfold protonDecayLifetimeProxy
  have hsq : alpha2 ^ 2 < alpha1 ^ 2 := by nlinarith
  have hden2 : 0 < alpha2 ^ 2 * m_p ^ 5 := by positivity
  have hden_lt : alpha2 ^ 2 * m_p ^ 5 < alpha1 ^ 2 * m_p ^ 5 :=
    mul_lt_mul_of_pos_right hsq (pow_pos hmp 5)
  exact div_lt_div_of_pos_left (pow_pos hMX 4) hden2 hden_lt

#print axioms kaloper_padilla_z3_trace_cancellation
#print axioms kaloper_padilla_trace_linearity
#print axioms proton_decay_lifetime_pos
#print axioms proton_decay_lifetime_monotone_mx
#print axioms proton_decay_lifetime_antitone_alpha

-- 16. MCHM5 coset unitarity sum rule: for xi <= 1, (kappa_V)^2 + xi = 1
theorem kappa_v_sq_plus_xi_exact (xi : ℝ) (hxi : xi ≤ 1) :
    kappaV xi ^ 2 + xi = 1 := by
  unfold kappaV
  have hnonneg : 0 ≤ 1 - xi := sub_nonneg.mpr hxi
  rw [Real.sq_sqrt hnonneg]
  ring

-- 17. Converse Weinberg sum rule: if c2 = -c1 with c1 != 0 and weinbergSum1 c1 c2 y1 y2 = 0,
--     then the Yukawa couplings must satisfy y1^2 = y2^2
theorem weinberg_sum1_vanishes_implies_equal_yukawa_sq (c1 c2 y1 y2 : ℝ)
    (hc1 : c1 ≠ 0) (hc : c2 = -c1) (hsum : weinbergSum1 c1 c2 y1 y2 = 0) :
    y1 ^ 2 = y2 ^ 2 := by
  unfold weinbergSum1 at hsum
  subst hc
  have hmul : c1 * (y1 ^ 2 - y2 ^ 2) = 0 := by
    calc c1 * (y1 ^ 2 - y2 ^ 2) = c1 * y1 ^ 2 + -c1 * y2 ^ 2 := by ring
      _ = 0 := hsum
  rcases mul_eq_zero.mp hmul with h | h
  · exact absurd h hc1
  · linarith

-- 18. For positive GUT coupling g_GUT > 0, raising the SU(5) breaking VEV v1 < v2
--     strictly increases the leptoquark gauge boson mass M_X
theorem leptoquark_mass_monotone_v24 (g_GUT v1 v2 : ℝ)
    (hg : 0 < g_GUT) (hlt : v1 < v2) :
    leptoquarkMass g_GUT v1 < leptoquarkMass g_GUT v2 := by
  unfold leptoquarkMass
  have h512 : 0 < Real.sqrt (5 / 12) := Real.sqrt_pos.mpr (by norm_num)
  exact mul_lt_mul_of_pos_left hlt (mul_pos h512 hg)

-- 19. Rescaling the leptoquark mass M_X by k scales the proton decay lifetime proxy by k^4
theorem proton_decay_lifetime_scale_mx (k M_X alpha_GUT m_p : ℝ) :
    protonDecayLifetimeProxy (k * M_X) alpha_GUT m_p =
      k ^ 4 * protonDecayLifetimeProxy M_X alpha_GUT m_p := by
  unfold protonDecayLifetimeProxy
  ring

-- 20. Joint canonical closure bridging UHFT twin-top Higgs coupling suppression,
--     Weinberg sum rule quadratic cancellation, Missing-Partner SU(5) threshold lift,
--     Kaloper-Padilla Z_3 vacuum-trace sequestering, and positive proton decay lifetime
theorem twin_top_gut_sequestering_canonical_closure
    (c1 y1 alpha0_inv delta_thresh t0 t1 t2 M_X alpha_GUT m_p : ℝ)
    (h0 : 0 < alpha0_inv) (hdelta : 0 < delta_thresh)
    (h_cancel : z3VacuumTrace t0 t1 t2 = 0)
    (hMX : 0 < M_X) (ha : 0 < alpha_GUT) (hmp : 0 < m_p) :
    xiParam 246.22 2568.7 < 0.01 ∧
      0 < 1 - kappaV (xiParam 246.22 2568.7) ∧
      weinbergSum1 c1 (-c1) y1 y1 = 0 ∧
      alpha0_inv < gutThresholdLift alpha0_inv delta_thresh ∧
      kaloperPadillaLambda (z3VacuumTrace t0 t1 t2) = 0 ∧
      0 < protonDecayLifetimeProxy M_X alpha_GUT m_p := by
  refine ⟨uhft_twin_top_higgs_coupling_bounds.1,
    uhft_twin_top_higgs_coupling_bounds.2.1,
    (twin_top_weinberg_sum_rules c1 (-c1) 1 1 y1 y1 rfl rfl).1,
    (missing_partner_gut_threshold_lift alpha0_inv delta_thresh h0 hdelta).1,
    kaloper_padilla_z3_trace_cancellation t0 t1 t2 h_cancel,
    proton_decay_lifetime_pos M_X alpha_GUT m_p hMX ha hmp⟩

#print axioms kappa_v_sq_plus_xi_exact
#print axioms weinberg_sum1_vanishes_implies_equal_yukawa_sq
#print axioms leptoquark_mass_monotone_v24
#print axioms proton_decay_lifetime_scale_mx
#print axioms twin_top_gut_sequestering_canonical_closure

end UHFT.TwinTopMissingPartnerSequestering20
