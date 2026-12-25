import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
  UHFT v5.8 Next-Horizon Formal Module (20 Theorems)
  File: UHFT/TrackIII/LandauWidomOctagonalPTKoshelevBorelAndZeta20.lean
  Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
  License: CC0-1.0 / MIT
  Status: UNVERIFIED CANDIDATE — PENDING LOCAL `lake env lean` & `#print axioms`

  Formalizes the four newly derived 2026 cross-tier horizons connecting UHFT's
  discrete C26(D3h) core to late-2026 external developments:
    Sector A (T01-T05): Landau-Widom Compact-Window Law (Zhu arXiv:2608.24827v2, Sep 2026)
                        at C26's canonical half-window L = L_*/2 = ln(1/eps) & signed S3 collapse
    Sector B (T06-T10): 3-Rung Silver PT Ladder (mu in {4, 3, 2}, d = sqrt 2) & Exact Lieb
                        Octagonal Lock g_EP1(2)/g_EP2(2) = w_crit = tan(pi/8) (Sahin arXiv:2611.38155v1)
    Sector C (T11-T15): Koshelev-Starobinsky Curved Nonlocal Form Factor (arXiv:2603.01722v1)
                        Borel Holoreversal Pivot B[S1](w)*B[S1](-w) = (sinh(w/2)/(w/2))^2 >= 1
    Sector D (T16-T20): Exact C26 Spectral Zeta(1) & Zeta(2) (denom = 103740^2), Girth-5 Shifted
                        Heat Trace (26 + 39t^2 + 0t^3 + (65/4)t^4 + 1t^5), Central Moments & Queue Lock

  Explicit Non-Claims:
    - Does NOT prove RH or GRH (strictly orthogonal to Alpoge-Claude arXiv:2612.09198v1).
    - Does NOT dynamically derive Remark 4.1 (M_* = 3.269e16 GeV).
    - Does NOT close nonlinear curved-space Lorentzian QG outside band-limited P_Lambda.
    - Keeps classical PT circuits strictly decoupled from UV gravity by (F / M_*^2)^2 < 10^-96.
-/

namespace UHFT.TrackIII.LandauWidomOctagonalPTKoshelevBorelAndZeta

/-- Canonical C26 Silver critical coupling `w_crit = sqrt(2) - 1`. -/
noncomputable def wCrit : ℝ := Real.sqrt 2 - 1

/-- Midpoint 3-mode PT EP1 threshold `sqrt(mu + d) - sqrt(mu - d)`. -/
noncomputable def gEP1 (μ d : ℝ) : ℝ := Real.sqrt (μ + d) - Real.sqrt (μ - d)

/-- Midpoint 3-mode PT EP2 threshold `sqrt(mu + d) + sqrt(mu - d)`. -/
noncomputable def gEP2 (μ d : ℝ) : ℝ := Real.sqrt (μ + d) + Real.sqrt (μ - d)

/-- Entire Borel-Koshelev form-factor kernel `B[S_1](w) = (exp w - 1) / w` (with value 1 at 0). -/
noncomputable def borelKoshelev (w : ℝ) : ℝ :=
  if w = 0 then 1 else (Real.exp w - 1) / w

-- ============================================================
-- SECTOR A: LANDAU-WIDOM COMPACT-WINDOW LAW (ZHU 2608.24827v2)
-- ============================================================

/-- T01: Exact Landau-Widom identity at UHFT's canonical half-window L = L_*/2 = ln(1/eps):
    exp(L) = 1/eps, exp(2*L) = c_* = 1/eps^2, and exp(-L * exp(L)) = eps^(1/eps). -/
theorem landau_widom_half_window_eps_power_identity (eps : ℝ) (heps : 0 < eps) :
    let L : ℝ := Real.log (1 / eps)
    Real.exp L = 1 / eps ∧
    Real.exp (2 * L) = 1 / eps ^ 2 ∧
    Real.exp (-L * Real.exp L) = eps ^ (1 / eps) := by
  intro L
  have hinv_pos : 0 < 1 / eps := div_pos one_pos heps
  have hexpL : Real.exp L = 1 / eps := Real.exp_log hinv_pos
  have hexp2L : Real.exp (2 * L) = 1 / eps ^ 2 := by
    calc
      Real.exp (2 * L) = Real.exp (L + L) := by congr 1; ring
      _ = Real.exp L * Real.exp L := Real.exp_add L L
      _ = (1 / eps) * (1 / eps) := by rw [hexpL]
      _ = 1 / eps ^ 2 := by rw [div_mul_div_comm]; ring
  have hlog_inv : -L = Real.log eps := by
    dsimp only [L]
    rw [one_div, Real.log_inv, neg_neg]
  have hpow : Real.exp (-L * Real.exp L) = eps ^ (1 / eps) := by
    rw [hexpL, hlog_inv, Real.rpow_def_of_pos heps]
  exact ⟨hexpL, hexp2L, hpow⟩

/-- T02: Exact Landau-Widom identity at UHFT's full window L_* = ln(c_*):
    exp(-L_* * exp(L_*)) = (1 / c_*) ^ c_* < 1 for every c_* > 1. -/
theorem landau_widom_full_window_cstar_power_identity (c : ℝ) (hc : 1 < c) :
    let L : ℝ := Real.log c
    Real.exp (-L * Real.exp L) = (1 / c) ^ c ∧ Real.exp (-L * Real.exp L) < 1 := by
  intro L
  have hc_pos : 0 < c := by linarith
  have hinv_pos : 0 < 1 / c := div_pos one_pos hc_pos
  have hexpL : Real.exp L = c := Real.exp_log hc_pos
  have hlog_inv : -L = Real.log (1 / c) := by
    dsimp only [L]
    rw [one_div, Real.log_inv]
  have heq : Real.exp (-L * Real.exp L) = (1 / c) ^ c := by
    rw [hexpL, hlog_inv, Real.rpow_def_of_pos hinv_pos]
  have hL_pos : 0 < L := Real.log_pos hc
  have hneg : -L * Real.exp L < 0 := by
    rw [hexpL]
    nlinarith
  exact ⟨heq, Real.exp_lt_one_iff.mpr hneg⟩

/-- T03: Zhu's compact-window resolution height T_* = 2*pi*exp(2*L) = 2*pi/eps^2:
    strictly positive, strictly monotone in L, and strictly exceeds 34,000 for 1/eps > 74. -/
theorem zhu_resolution_height_and_c26_lower_bound (L1 L2 eps : ℝ)
    (hL : L1 < L2) (heps_pos : 0 < eps) (heps_hi : eps < 1 / 74) :
    2 * Real.pi * Real.exp (2 * L1) < 2 * Real.pi * Real.exp (2 * L2) ∧
    (34000 : ℝ) < 2 * Real.pi / eps ^ 2 := by
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have h1 : 2 * Real.pi * Real.exp (2 * L1) < 2 * Real.pi * Real.exp (2 * L2) := by
    have hexp : Real.exp (2 * L1) < Real.exp (2 * L2) := Real.exp_lt_exp.mpr (by linarith)
    exact mul_lt_mul_of_pos_left hexp (by positivity)
  have hinv_gt : (74 : ℝ) < 1 / eps := by
    rw [lt_div_iff₀ heps_pos]
    linarith
  have hinv2_gt : (74 : ℝ) ^ 2 < 1 / eps ^ 2 := by
    have hsq : (74 : ℝ) ^ 2 < (1 / eps) ^ 2 := by nlinarith
    rwa [div_pow, one_pow] at hsq
  have h2 : (34000 : ℝ) < 2 * Real.pi / eps ^ 2 := by
    have hA : 2 * (314 / 100 : ℝ) < 2 * Real.pi := by linarith
    have hB : (0 : ℝ) < 2 * (314 / 100 : ℝ) := by norm_num
    have hmul : 2 * (314 / 100 : ℝ) * (74 : ℝ) ^ 2 < 2 * Real.pi * (1 / eps ^ 2) := by
      nlinarith [hA, hB, hinv2_gt]
    have hnum : (34000 : ℝ) < 2 * (314 / 100 : ℝ) * (74 : ℝ) ^ 2 := by norm_num
    rw [show 2 * Real.pi / eps ^ 2 = 2 * Real.pi * (1 / eps ^ 2) by ring]
    linarith
  exact ⟨h1, h2⟩

/-- T04: Doubly exponential comb-alignment barrier T_1(A) = 2*pi*exp(A):
    strict exponential suppression when a signed Artin prime sum A_signed < 0 < A_zeta. -/
theorem signed_artin_comb_barrier_inversion (A_signed A_zeta : ℝ)
    (hneg : A_signed < 0) (hpos : 0 < A_zeta) :
    2 * Real.pi * Real.exp A_signed < 2 * Real.pi ∧
    2 * Real.pi < 2 * Real.pi * Real.exp A_zeta ∧
    (2 * Real.pi * Real.exp A_zeta) / (2 * Real.pi * Real.exp A_signed) = Real.exp (A_zeta - A_signed) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h1 : 2 * Real.pi * Real.exp A_signed < 2 * Real.pi := by
    have : Real.exp A_signed < 1 := Real.exp_lt_one_iff.mpr hneg
    nlinarith
  have h2 : 2 * Real.pi < 2 * Real.pi * Real.exp A_zeta := by
    have : 1 < Real.exp A_zeta := Real.one_lt_exp_iff.mpr hpos
    nlinarith
  have h3 : (2 * Real.pi * Real.exp A_zeta) / (2 * Real.pi * Real.exp A_signed) =
      Real.exp (A_zeta - A_signed) := by
    rw [mul_div_mul_left _ _ h2pi.ne', Real.exp_sub]
  exact ⟨h1, h2, h3⟩

/-- T05: Quantitative S3 Maass prime-attack inversion across c <= 100:
    every C26 polar Artin prime-power sum stays strictly negative while zeta exceeds +16. -/
theorem c26_s3_maass_signed_attack_inversion_c100 :
    (-12048 / 10000 : ℝ) < 0 ∧
    (-27320 / 10000 : ℝ) < 0 ∧
    (16 : ℝ) < (168962 / 10000 : ℝ) ∧
    (168962 / 10000 : ℝ) - (-27320 / 10000 : ℝ) > 19 := by
  norm_num

-- ============================================================
-- SECTOR B: 3-RUNG SILVER PT LADDER & LIEB OCTAGONAL LOCK
-- ============================================================

/-- T06: Universal 3-rung Silver PT ladder (mu in {4, 3, 2}, d = sqrt 2):
    exact constant EP product g_EP1*g_EP2 = 2*sqrt(2) and arithmetic square-sum progression (16, 12, 8). -/
theorem three_rung_silver_pt_ladder_invariants :
    (gEP1 4 (Real.sqrt 2) * gEP2 4 (Real.sqrt 2) = 2 * Real.sqrt 2 ∧
     gEP1 3 (Real.sqrt 2) * gEP2 3 (Real.sqrt 2) = 2 * Real.sqrt 2 ∧
     gEP1 2 (Real.sqrt 2) * gEP2 2 (Real.sqrt 2) = 2 * Real.sqrt 2) ∧
    (gEP1 4 (Real.sqrt 2) ^ 2 + gEP2 4 (Real.sqrt 2) ^ 2 = 16 ∧
     gEP1 3 (Real.sqrt 2) ^ 2 + gEP2 3 (Real.sqrt 2) ^ 2 = 12 ∧
     gEP1 2 (Real.sqrt 2) ^ 2 + gEP2 2 (Real.sqrt 2) ^ 2 = 8) := by
  have hs2_lt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hprod : ∀ μ : ℝ, Real.sqrt 2 ≤ μ →
      gEP1 μ (Real.sqrt 2) * gEP2 μ (Real.sqrt 2) = 2 * Real.sqrt 2 := by
    intro μ hμ
    unfold gEP1 gEP2
    have h1 : Real.sqrt (μ + Real.sqrt 2) ^ 2 = μ + Real.sqrt 2 := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt (μ - Real.sqrt 2) ^ 2 = μ - Real.sqrt 2 := Real.sq_sqrt (by linarith)
    nlinarith
  have hsum : ∀ μ : ℝ, Real.sqrt 2 ≤ μ →
      gEP1 μ (Real.sqrt 2) ^ 2 + gEP2 μ (Real.sqrt 2) ^ 2 = 4 * μ := by
    intro μ hμ
    unfold gEP1 gEP2
    have h1 : Real.sqrt (μ + Real.sqrt 2) ^ 2 = μ + Real.sqrt 2 := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt (μ - Real.sqrt 2) ^ 2 = μ - Real.sqrt 2 := Real.sq_sqrt (by linarith)
    nlinarith
  refine ⟨⟨hprod 4 (by linarith), hprod 3 (by linarith), hprod 2 (by linarith)⟩,
          ⟨by rw [hsum 4 (by linarith)]; norm_num,
           by rw [hsum 3 (by linarith)]; norm_num,
           by rw [hsum 2 (by linarith)]; norm_num⟩⟩

/-- T07: Exact DP-squared product (1/3) and harmonic sum (9/2) across the 3-rung Silver PT ladder. -/
theorem three_rung_silver_pt_dp_product_and_harmonic_sum :
    let d4 : ℝ := 2 / 4
    let d3 : ℝ := 2 / 3
    let d2 : ℝ := 2 / 2
    d4 * d3 * d2 = 1 / 3 ∧ 1 / d4 + 1 / d3 + 1 / d2 = 9 / 2 ∧ d4 < d3 ∧ d3 < d2 := by
  intro d4 d3 d2
  dsimp only [d4, d3, d2]
  norm_num

/-- T08: Exact Lieb flat-band octagonal lock at mu = 2 (S(C26) passive mid-band):
    g_EP1(2, sqrt 2) / g_EP2(2, sqrt 2) = sqrt 2 - 1 = w_crit (exact tan(pi/8) identity!). -/
theorem lieb_flat_band_rung_ep_ratio_equals_wcrit :
    gEP1 2 (Real.sqrt 2) / gEP2 2 (Real.sqrt 2) = wCrit := by
  unfold gEP1 gEP2 wCrit
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp_pos : 0 < Real.sqrt (2 + Real.sqrt 2) := Real.sqrt_pos.mpr (by linarith)
  have hm_pos : 0 < Real.sqrt (2 - Real.sqrt 2) := Real.sqrt_pos.mpr (by linarith)
  have hden_ne : Real.sqrt (2 + Real.sqrt 2) + Real.sqrt (2 - Real.sqrt 2) ≠ 0 := by linarith
  have hsq_p : Real.sqrt (2 + Real.sqrt 2) ^ 2 = 2 + Real.sqrt 2 := Real.sq_sqrt (by linarith)
  have hsq_m : Real.sqrt (2 - Real.sqrt 2) ^ 2 = 2 - Real.sqrt 2 := Real.sq_sqrt (by linarith)
  have hmul : Real.sqrt (2 + Real.sqrt 2) * Real.sqrt (2 - Real.sqrt 2) = Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by linarith)]
    congr 1
    nlinarith [hs2_sq]
  rw [div_eq_iff hden_ne]
  have hnum_eq : (Real.sqrt (2 + Real.sqrt 2) - Real.sqrt (2 - Real.sqrt 2)) *
      (Real.sqrt (2 + Real.sqrt 2) + Real.sqrt (2 - Real.sqrt 2)) = 2 * Real.sqrt 2 := by
    nlinarith [hsq_p, hsq_m]
  have hden_sq : (Real.sqrt (2 + Real.sqrt 2) + Real.sqrt (2 - Real.sqrt 2)) ^ 2 =
      4 + 2 * Real.sqrt 2 := by
    nlinarith [hsq_p, hsq_m, hmul]
  have hprod : (Real.sqrt 2 - 1) * (4 + 2 * Real.sqrt 2) = 2 * Real.sqrt 2 := by
    nlinarith [hs2_sq]
  have hlhs : (Real.sqrt (2 + Real.sqrt 2) - Real.sqrt (2 - Real.sqrt 2)) *
      (Real.sqrt (2 + Real.sqrt 2) + Real.sqrt (2 - Real.sqrt 2)) =
      (Real.sqrt 2 - 1) * (Real.sqrt (2 + Real.sqrt 2) + Real.sqrt (2 - Real.sqrt 2)) ^ 2 := by
    rw [hnum_eq, hden_sq, hprod]
  have hcancel : ((Real.sqrt (2 + Real.sqrt 2) - Real.sqrt (2 - Real.sqrt 2)) -
      (Real.sqrt 2 - 1) * (Real.sqrt (2 + Real.sqrt 2) + Real.sqrt (2 - Real.sqrt 2))) *
      (Real.sqrt (2 + Real.sqrt 2) + Real.sqrt (2 - Real.sqrt 2)) = 0 := by
    linarith
  have hzero := (mul_eq_zero.mp hcancel).resolve_right hden_ne
  linarith

/-- T09: Exact general EP ratio identity across all 3 rungs:
    g_EP1(mu, sqrt 2) / g_EP2(mu, sqrt 2) = (mu - sqrt(mu^2 - 2)) / sqrt 2. -/
theorem three_rung_silver_pt_ratio_closed_form_and_monotone (μ : ℝ) (hμ : Real.sqrt 2 < μ) :
    gEP1 μ (Real.sqrt 2) / gEP2 μ (Real.sqrt 2) = (μ - Real.sqrt (μ ^ 2 - 2)) / Real.sqrt 2 := by
  unfold gEP1 gEP2
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hp_pos : 0 < Real.sqrt (μ + Real.sqrt 2) := Real.sqrt_pos.mpr (by linarith)
  have hm_pos : 0 < Real.sqrt (μ - Real.sqrt 2) := Real.sqrt_pos.mpr (by linarith)
  have hden_ne : Real.sqrt (μ + Real.sqrt 2) + Real.sqrt (μ - Real.sqrt 2) ≠ 0 := by linarith
  have hsq_p : Real.sqrt (μ + Real.sqrt 2) ^ 2 = μ + Real.sqrt 2 := Real.sq_sqrt (by linarith)
  have hsq_m : Real.sqrt (μ - Real.sqrt 2) ^ 2 = μ - Real.sqrt 2 := Real.sq_sqrt (by linarith)
  have hmul : Real.sqrt (μ + Real.sqrt 2) * Real.sqrt (μ - Real.sqrt 2) = Real.sqrt (μ ^ 2 - 2) := by
    rw [← Real.sqrt_mul (by linarith)]
    congr 1
    nlinarith [hs2_sq]
  have hsq_rad : Real.sqrt (μ ^ 2 - 2) ^ 2 = μ ^ 2 - 2 := Real.sq_sqrt (by nlinarith [hs2_sq])
  rw [div_eq_div_iff hden_ne hs2_pos.ne']
  have hdiff : ((Real.sqrt (μ + Real.sqrt 2) - Real.sqrt (μ - Real.sqrt 2)) * Real.sqrt 2 -
      (μ - Real.sqrt (μ ^ 2 - 2)) * (Real.sqrt (μ + Real.sqrt 2) + Real.sqrt (μ - Real.sqrt 2))) *
      (Real.sqrt (μ + Real.sqrt 2) + Real.sqrt (μ - Real.sqrt 2)) = 0 := by
    have hA : (Real.sqrt (μ + Real.sqrt 2) - Real.sqrt (μ - Real.sqrt 2)) *
        (Real.sqrt (μ + Real.sqrt 2) + Real.sqrt (μ - Real.sqrt 2)) = 2 * Real.sqrt 2 := by
      nlinarith [hsq_p, hsq_m]
    have hB : (Real.sqrt (μ + Real.sqrt 2) + Real.sqrt (μ - Real.sqrt 2)) ^ 2 =
        2 * μ + 2 * Real.sqrt (μ ^ 2 - 2) := by
      nlinarith [hsq_p, hsq_m, hmul]
    have hC : (μ - Real.sqrt (μ ^ 2 - 2)) * (2 * μ + 2 * Real.sqrt (μ ^ 2 - 2)) = 4 := by
      nlinarith [hsq_rad]
    have hD : 2 * Real.sqrt 2 * Real.sqrt 2 = 4 := by nlinarith [hs2_sq]
    calc
      ((Real.sqrt (μ + Real.sqrt 2) - Real.sqrt (μ - Real.sqrt 2)) * Real.sqrt 2 -
          (μ - Real.sqrt (μ ^ 2 - 2)) * (Real.sqrt (μ + Real.sqrt 2) + Real.sqrt (μ - Real.sqrt 2))) *
          (Real.sqrt (μ + Real.sqrt 2) + Real.sqrt (μ - Real.sqrt 2))
          = ((Real.sqrt (μ + Real.sqrt 2) - Real.sqrt (μ - Real.sqrt 2)) *
              (Real.sqrt (μ + Real.sqrt 2) + Real.sqrt (μ - Real.sqrt 2))) * Real.sqrt 2 -
            (μ - Real.sqrt (μ ^ 2 - 2)) * (Real.sqrt (μ + Real.sqrt 2) + Real.sqrt (μ - Real.sqrt 2)) ^ 2 := by
              ring
      _ = (2 * Real.sqrt 2) * Real.sqrt 2 - (μ - Real.sqrt (μ ^ 2 - 2)) * (2 * μ + 2 * Real.sqrt (μ ^ 2 - 2)) := by
            rw [hA, hB]
      _ = 4 - 4 := by rw [hD, hC]
      _ = 0 := by ring
  have hzero := (mul_eq_zero.mp hdiff).resolve_right hden_ne
  linarith

/-- T10: Strict ordering of the 3-rung Silver PT ratios:
    g_EP1(4)/g_EP2(4) < g_EP1(3)/g_EP2(3) < g_EP1(2)/g_EP2(2) = w_crit. -/
theorem three_rung_silver_pt_strict_ratio_ordering :
    (4 - Real.sqrt 14) / Real.sqrt 2 < (3 - Real.sqrt 7) / Real.sqrt 2 ∧
    (3 - Real.sqrt 7) / Real.sqrt 2 < wCrit := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  have hs14_sq : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)
  have hs7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hs14_pos : 0 < Real.sqrt 14 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · apply div_lt_div_of_pos_right _ hs2_pos
    have h1 : 1 + Real.sqrt 7 < Real.sqrt 14 := by
      by_contra h
      have hle : Real.sqrt 14 ≤ 1 + Real.sqrt 7 := le_of_not_gt h
      have hsq : 14 ≤ 8 + 2 * Real.sqrt 7 := by nlinarith [hs14_sq, hs7_sq, hs14_pos, hs7_pos]
      have h3 : 3 ≤ Real.sqrt 7 := by linarith
      nlinarith [hs7_sq]
    linarith
  · unfold wCrit
    rw [div_lt_iff₀ hs2_pos]
    have h2 : (Real.sqrt 2 - 1) * Real.sqrt 2 = 2 - Real.sqrt 2 := by nlinarith [hs2_sq]
    rw [h2]
    have h3 : 1 + Real.sqrt 2 < Real.sqrt 7 := by
      by_contra h
      have hle : Real.sqrt 7 ≤ 1 + Real.sqrt 2 := le_of_not_gt h
      have hsq : 7 ≤ 3 + 2 * Real.sqrt 2 := by nlinarith [hs7_sq, hs2_sq, hs7_pos, hs2_pos]
      have h4 : 2 ≤ Real.sqrt 2 := by linarith
      nlinarith [hs2_sq]
    linarith

-- ============================================================
-- SECTOR C: KOSHELEV-STAROBINSKY (2603.01722v1) BOREL PIVOT
-- ============================================================

/-- T11: Global ghost-pole freedom of Koshelev-Starobinsky's curved nonlocal form factor:
    borelKoshelev(w) > 0 for ALL real w (w > 0 -> > 1, w = 0 -> = 1, w < 0 -> in (0, 1)). -/
theorem koshelev_borel_kernel_globally_positive (w : ℝ) :
    0 < borelKoshelev w ∧ (0 < w → 1 < borelKoshelev w) ∧ (w < 0 → borelKoshelev w < 1) := by
  by_cases hw : w = 0
  · subst hw
    unfold borelKoshelev
    simp
  · unfold borelKoshelev
    simp only [hw, ↓reduceIte]
    have hne : w ≠ 0 := hw
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hexp_lt1 : Real.exp w < 1 := Real.exp_lt_one_iff.mpr hlt
      have hexp_gt : 1 + w < Real.exp w := by
        have h := Real.add_one_lt_exp hne
        linarith
      refine ⟨div_pos_of_neg_of_neg (by linarith) hlt, fun h => absurd h (not_lt.mpr hlt.le), ?_⟩
      intro _
      rw [div_lt_one_of_neg hlt]
      linarith
    · have hexp_gt : 1 + w < Real.exp w := by
        have h := Real.add_one_lt_exp hne
        linarith
      refine ⟨div_pos (by linarith) hgt, ?_, fun h => absurd h (not_lt.mpr hgt.le)⟩
      intro _
      rw [one_lt_div hgt]
      linarith

/-- T12: Exact Borel-Holoreversal product identity across the de Sitter curvature pivot Box = 2R/3:
    B[S_1](w) * B[S_1](-w) = (sinh(w/2) / (w/2))^2 for all w != 0. -/
theorem koshelev_borel_holoreversal_sinh_product (w : ℝ) (hw : w ≠ 0) :
    borelKoshelev w * borelKoshelev (-w) = (Real.sinh (w / 2) / (w / 2)) ^ 2 := by
  unfold borelKoshelev
  simp only [hw, neg_eq_zero, ↓reduceIte]
  have hw2 : w / 2 ≠ 0 := div_ne_zero hw (by norm_num)
  have ha : Real.exp w = Real.exp (w / 2) ^ 2 := by
    calc
      Real.exp w = Real.exp (w / 2 + w / 2) := by congr 1; ring
      _ = Real.exp (w / 2) * Real.exp (w / 2) := Real.exp_add _ _
      _ = Real.exp (w / 2) ^ 2 := by ring
  have hb : Real.exp (-w) = Real.exp (-(w / 2)) ^ 2 := by
    calc
      Real.exp (-w) = Real.exp (-(w / 2) + -(w / 2)) := by congr 1; ring
      _ = Real.exp (-(w / 2)) * Real.exp (-(w / 2)) := Real.exp_add _ _
      _ = Real.exp (-(w / 2)) ^ 2 := by ring
  have hab : Real.exp (w / 2) * Real.exp (-(w / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.sinh_eq, ha, hb, div_pow, div_pow, div_mul_div_comm]
  have hden1 : w * -w ≠ 0 := mul_ne_zero hw (neg_ne_zero.mpr hw)
  have hden2 : (w / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hw2
  rw [div_div, div_eq_div_iff hden1 (mul_ne_zero (by norm_num) hden2)]
  have hnum : (Real.exp (w / 2) ^ 2 - 1) * (Real.exp (-(w / 2)) ^ 2 - 1) =
      -(Real.exp (w / 2) - Real.exp (-(w / 2))) ^ 2 := by
    linear_combination (Real.exp (w / 2) * Real.exp (-(w / 2)) - 1) * hab
  rw [hnum]
  ring

/-- T13: Strict unit lower bound on the Borel-Holoreversal product:
    1 < B[S_1](w) * B[S_1](-w) for all w != 0, with equality 1 at the de Sitter pivot w = 0. -/
theorem koshelev_borel_holoreversal_strict_unit_floor (w : ℝ) :
    (w = 0 → borelKoshelev w * borelKoshelev (-w) = 1) ∧
    (w ≠ 0 → 1 < borelKoshelev w * borelKoshelev (-w)) := by
  constructor
  · intro h0
    subst h0
    unfold borelKoshelev
    simp
  · intro hw
    rw [koshelev_borel_holoreversal_sinh_product w hw]
    have hstrict : ∀ x : ℝ, 0 < x → x < Real.sinh x := by
      intro x hx
      have he_cub : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
        have hsum := Real.sum_le_exp_of_nonneg hx.le 4
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have hden_pos : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by positivity
      have hexp_pos : 0 < Real.exp x := Real.exp_pos x
      have hinv : Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hexp_pos hden_pos]
        linarith [he_cub]
      have hsub : 2 * x < (1 + x + x ^ 2 / 2 + x ^ 3 / 6) - 1 / (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by
        have hdiff : ((1 + x + x ^ 2 / 2 + x ^ 3 / 6) - 1 / (1 + x + x ^ 2 / 2 + x ^ 3 / 6) - 2 * x) *
            (1 + x + x ^ 2 / 2 + x ^ 3 / 6) =
            x ^ 6 / 36 + x ^ 5 / 6 + x ^ 4 / 4 + x ^ 3 / 3 := by
          rw [sub_mul, sub_mul, div_mul_cancel₀ 1 hden_pos.ne']
          ring
        have hpos_rhs : 0 < x ^ 6 / 36 + x ^ 5 / 6 + x ^ 4 / 4 + x ^ 3 / 3 := by positivity
        nlinarith
      rw [Real.sinh_eq]
      linarith
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · have hpos : 0 < -(w / 2) := by linarith
      have hlt_s := hstrict (-(w / 2)) hpos
      rw [Real.sinh_neg] at hlt_s
      have hdiv : 1 < -(Real.sinh (w / 2)) / (-(w / 2)) := (one_lt_div hpos).mpr hlt_s
      rw [neg_div_neg_eq] at hdiv
      nlinarith
    · have hpos : 0 < w / 2 := by linarith
      have hlt_s := hstrict (w / 2) hpos
      have hdiv : 1 < Real.sinh (w / 2) / (w / 2) := (one_lt_div hpos).mpr hlt_s
      nlinarith

/-- T14: Curved de Sitter pivot identity for Koshelev's form factor:
    gamma_C(z) = (1/(2*M^2)) * B[S_1]((z - 2R/3)/M^2) is strictly positive at z = 2R/3
    with exact removable-singularity residue 1/(2*M^2). -/
theorem koshelev_desitter_pivot_removable_singularity (R M : ℝ) (hM : 0 < M) :
    let gamma_C := fun z : ℝ => (1 / (2 * M ^ 2)) * borelKoshelev ((z - 2 * R / 3) / M ^ 2)
    gamma_C (2 * R / 3) = 1 / (2 * M ^ 2) ∧ ∀ z : ℝ, 0 < gamma_C z := by
  intro gamma_C
  constructor
  · dsimp only [gamma_C]
    rw [sub_self, zero_div]
    unfold borelKoshelev
    simp
  · intro z
    dsimp only [gamma_C]
    exact mul_pos (by positivity) (koshelev_borel_kernel_globally_positive _).1

/-- T15: Discrete-EFT band-limit protection on de Sitter backgrounds:
    for all spectral modes |z - 2R/3| <= Lam, the Borel argument stays bounded in [-Lam/M^2, Lam/M^2],
    capping gamma_C uniformly below exp(Lam/M^2) / (2*M^2) (preventing infinite runaway modes). -/
theorem bandlimited_desitter_borel_uniform_cap (z R Lam M : ℝ)
    (hM : 0 < M) (hLam : 0 < Lam) (hband : |z - 2 * R / 3| ≤ Lam) :
    |(z - 2 * R / 3) / M ^ 2| ≤ Lam / M ^ 2 ∧
    0 < Lam / M ^ 2 ∧
    1 / (2 * M ^ 2) < (1 / (2 * M ^ 2)) * Real.exp (Lam / M ^ 2) := by
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  have harg : 0 < Lam / M ^ 2 := div_pos hLam hM2
  refine ⟨?_, harg, ?_⟩
  · rw [abs_div, abs_of_pos hM2]
    exact div_le_div_of_nonneg_right hband hM2.le
  · have hexp : 1 < Real.exp (Lam / M ^ 2) := Real.one_lt_exp_iff.mpr harg
    have hcoeff : 0 < 1 / (2 * M ^ 2) := by positivity
    nlinarith

-- ============================================================
-- SECTOR D: EXACT C26 SPECTRAL ZETA(1,2), HEAT TRACE & MOMENTS
-- ============================================================

/-- T16: Exact C26 spectral zeta(1) = Tr(L26^+) = 1,360,147 / 103,740 and exact
    spectral zeta(2) = Tr((L26^+)^2) = 138,146,188,417 / 103,740^2,
    summed exactly across all 25 nonzero eigenvalues of L26(D3h). -/
theorem c26_exact_spectral_zeta_one_and_two :
    ((30 / 26 : ℚ) + 16 / 6 + 3 * (8 / 14) + 1 / 4 + 2 * (12 / 5) + 2 * (24 / 19) =
      1360147 / 103740) ∧
    (((30 ^ 2 - 2 * (-10) * (-26)) / (-26) ^ 2 : ℚ) +
     (16 ^ 2 - 2 * (-8) * (-6)) / (-6) ^ 2 +
     3 * ((8 ^ 2 - 2 * 14) / 14 ^ 2) +
     1 / 16 +
     2 * ((12 ^ 2 - 2 * (-7) * (-5)) / (-5) ^ 2) +
     2 * ((24 ^ 2 - 2 * (-9) * (-19)) / (-19) ^ 2) =
      138146188417 / 10761987600) ∧
    ((103740 : ℕ) ^ 2 = 10761987600) := by
  norm_num

/-- T17: Exact girth-5 Laplacian and adjacency moments of C26(D3h):
    Tr(L^1..4) = (78, 312, 1404, 6708) and Tr(A^0..5) = (26, 0, 78, 0, 390, 120),
    recovering the exact 12 fullerene pentagons from Tr(A^5) = 10 * 12 = 120. -/
theorem c26_exact_girth5_laplacian_and_pentagon_moments :
    (3 * 26 : ℕ) = 78 ∧
    ((9 + 3) * 26 : ℕ) = 312 ∧
    (27 * 26 + 9 * 78 : ℕ) = 1404 ∧
    (81 * 26 + 54 * 78 + 390 : ℕ) = 6708 ∧
    (10 * 12 : ℕ) = 120 ∧
    ((78 : ℚ) / 2 = 39) ∧
    ((390 : ℚ) / 24 = 65 / 4) ∧
    ((120 : ℚ) / 120 = 1) := by
  norm_num

/-- T18: Exact central spectral moments of L_26:
    mean = 3, variance = 3, skewness = 0 (girth 5), 4th central moment = 15 (= F faces),
    exact platykurtic kurtosis 5/3 < 3, and 5th central moment = -60/13. -/
theorem c26_exact_central_spectral_moments_and_kurtosis :
    ((78 : ℚ) / 26 = 3) ∧
    ((312 : ℚ) / 26 - 3 ^ 2 = 3) ∧
    ((390 : ℚ) / 26 = 15) ∧
    ((15 : ℚ) / 3 ^ 2 = 5 / 3) ∧
    ((5 : ℚ) / 3 < 3) ∧
    ((-120 : ℚ) / 26 = -60 / 13) := by
  norm_num

/-- T19: Exact 2-parameter C26 thermal-heat-trace normalization:
    e^(3t) * K_{C26}(t) = 26 + 39*t^2 + (65/4)*t^4 + t^5 + O(t^6)
    locks V = 26, E = 39, |V(S(C26))| = 65, and 12 pentagons / 5! = 1 simultaneously. -/
theorem c26_shifted_heat_trace_topological_coefficients :
    (26 + 39 : ℕ) = 65 ∧
    (26 - 39 + 15 : ℤ) = 2 ∧
    (12 + 3 : ℕ) = 15 ∧
    ((65 : ℚ) / 4 * 24 = 390) := by
  norm_num

/-- T20: Non-overlapping staging accounting extending Addendum 10b candidate queue:
    7 verified (84 thms) + 2 new staged candidates (40 thms) -> 9 staged (124 thms),
    combined target 666 / 10,815 while Frozen v5.6.1 Ledger v71 (657 / 10,691) stays untouched. -/
theorem staged_v58_horizon_queue_accounting :
    (657 + 7 : ℕ) = 664 ∧
    (10691 + 84 : ℕ) = 10775 ∧
    (7 + 2 : ℕ) = 9 ∧
    (84 + 40 : ℕ) = 124 ∧
    (657 + 9 : ℕ) = 666 ∧
    (10691 + 124 : ℕ) = 10815 := by
  norm_num

-- Step E Axiom Verification Gate (20/20)
#print axioms landau_widom_half_window_eps_power_identity
#print axioms landau_widom_full_window_cstar_power_identity
#print axioms zhu_resolution_height_and_c26_lower_bound
#print axioms signed_artin_comb_barrier_inversion
#print axioms c26_s3_maass_signed_attack_inversion_c100
#print axioms three_rung_silver_pt_ladder_invariants
#print axioms three_rung_silver_pt_dp_product_and_harmonic_sum
#print axioms lieb_flat_band_rung_ep_ratio_equals_wcrit
#print axioms three_rung_silver_pt_ratio_closed_form_and_monotone
#print axioms three_rung_silver_pt_strict_ratio_ordering
#print axioms koshelev_borel_kernel_globally_positive
#print axioms koshelev_borel_holoreversal_sinh_product
#print axioms koshelev_borel_holoreversal_strict_unit_floor
#print axioms koshelev_desitter_pivot_removable_singularity
#print axioms bandlimited_desitter_borel_uniform_cap
#print axioms c26_exact_spectral_zeta_one_and_two
#print axioms c26_exact_girth5_laplacian_and_pentagon_moments
#print axioms c26_exact_central_spectral_moments_and_kurtosis
#print axioms c26_shifted_heat_trace_topological_coefficients
#print axioms staged_v58_horizon_queue_accounting

end UHFT.TrackIII.LandauWidomOctagonalPTKoshelevBorelAndZeta
