import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace UHFT.AdelicQESHorizonBridge20

noncomputable def alphaScale (nu1 : ℝ) : ℝ :=
  Real.exp (2 * Real.pi / (3 * nu1))

noncomputable def epsScale (nu1 : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi / (3 * nu1))

noncomputable def adelicRung (ellStar nu1 : ℝ) (N : ℕ) : ℝ :=
  ellStar * (alphaScale nu1) ^ N

noncomputable def kerrRPlus (M a : ℝ) : ℝ :=
  M + Real.sqrt (M ^ 2 - a ^ 2)

noncomputable def kerrQESRadius (M a ellStar nu1 : ℝ) : ℝ :=
  kerrRPlus M a + ellStar * Real.sqrt nu1

-- 1. The Kerr QES island radius r_QES = r_+ + ell_* * sqrt(nu1) lies strictly outside
--    the classical outer event horizon r_+ whenever ell_* > 0 and nu1 > 0
theorem qes_island_strictly_outside_horizon (M a ellStar nu1 : ℝ)
    (hell : 0 < ellStar) (hnu : 0 < nu1) :
    kerrRPlus M a < kerrQESRadius M a ellStar nu1 := by
  unfold kerrQESRadius
  have hsq : 0 < Real.sqrt nu1 := Real.sqrt_pos.mpr hnu
  have hpos : 0 < ellStar * Real.sqrt nu1 := mul_pos hell hsq
  linarith

-- 2. Exact QES island radial shift outside the Kerr outer horizon: r_QES - r_+ = ell_* * sqrt(nu1)
theorem qes_island_shift_formula (M a ellStar nu1 : ℝ) :
    kerrQESRadius M a ellStar nu1 - kerrRPlus M a = ellStar * Real.sqrt nu1 := by
  unfold kerrQESRadius
  ring

-- 3. For fixed M, a, and nu1 > 0, increasing the nonlocality length ell_* strictly increases r_QES
theorem qes_island_monotone_ell (M a ell1 ell2 nu1 : ℝ)
    (hnu : 0 < nu1) (hlt : ell1 < ell2) :
    kerrQESRadius M a ell1 nu1 < kerrQESRadius M a ell2 nu1 := by
  unfold kerrQESRadius
  have hsq : 0 < Real.sqrt nu1 := Real.sqrt_pos.mpr hnu
  have hmul : ell1 * Real.sqrt nu1 < ell2 * Real.sqrt nu1 := mul_lt_mul_of_pos_right hlt hsq
  linarith

-- 4. Exact two-rung bridge between the UHFT cosmic horizon (N = 78) and BAO sound horizon (N = 76)
theorem cosmic_to_bao_rung_ratio_exact (ellStar nu1 : ℝ) (hell : ellStar ≠ 0) :
    adelicRung ellStar nu1 78 / adelicRung ellStar nu1 76 = (alphaScale nu1) ^ 2 := by
  unfold adelicRung alphaScale
  have hexp_ne : Real.exp (2 * Real.pi / (3 * nu1)) ≠ 0 := Real.exp_ne_zero _
  rw [div_eq_iff (mul_ne_zero hell (pow_ne_zero 76 hexp_ne))]
  ring

-- 5. Scale-free ratio between the Kerr QES island offset (r_QES - r_+) and the 81.6 Gly
--    cosmic horizon (adelicRung 78): ell_* cancels identically
theorem qes_offset_to_cosmic_horizon_ratio (M a ellStar nu1 : ℝ) (hell : ellStar ≠ 0) :
    (kerrQESRadius M a ellStar nu1 - kerrRPlus M a) / adelicRung ellStar nu1 78 =
      Real.sqrt nu1 / (alphaScale nu1) ^ 78 := by
  unfold kerrQESRadius adelicRung
  have hsub : kerrRPlus M a + ellStar * Real.sqrt nu1 - kerrRPlus M a = ellStar * Real.sqrt nu1 := by
    ring
  rw [hsub]
  have halpha_ne : (alphaScale nu1) ^ 78 ≠ 0 := by
    unfold alphaScale
    exact pow_ne_zero 78 (Real.exp_ne_zero _)
  rw [div_eq_div_iff (mul_ne_zero hell halpha_ne) halpha_ne]
  ring

-- 6. Fundamental UV/IR duality: alpha_scale * eps_scale = 1 for all nu1
theorem alpha_eps_reciprocal (nu1 : ℝ) :
    alphaScale nu1 * epsScale nu1 = 1 := by
  unfold alphaScale epsScale
  rw [← Real.exp_add]
  have hzero : 2 * Real.pi / (3 * nu1) + -2 * Real.pi / (3 * nu1) = 0 := by ring
  rw [hzero, Real.exp_zero]

-- 7. QES island radius bounds between extremal (M) and Schwarzschild (2M) shifted horizons
theorem qes_radius_sub_extremal_bounds (M a ellStar nu1 : ℝ)
    (hM : 0 ≤ M) (hsub : a ^ 2 ≤ M ^ 2) :
    M + ellStar * Real.sqrt nu1 ≤ kerrQESRadius M a ellStar nu1 ∧
      kerrQESRadius M a ellStar nu1 ≤ 2 * M + ellStar * Real.sqrt nu1 := by
  unfold kerrQESRadius kerrRPlus
  have _ := hsub
  have hsq0 : 0 ≤ Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_nonneg _
  have hsqM : Real.sqrt (M ^ 2 - a ^ 2) ≤ M := by
    rw [Real.sqrt_le_left hM]
    nlinarith [sq_nonneg a]
  exact ⟨by linarith, by linarith⟩

-- 8. Every rung on the Adelic scale ladder is strictly positive for ell_* > 0
theorem adelic_rung_pos (ellStar nu1 : ℝ) (N : ℕ) (hell : 0 < ellStar) :
    0 < adelicRung ellStar nu1 N := by
  unfold adelicRung alphaScale
  exact mul_pos hell (pow_pos (Real.exp_pos _) N)

-- 9. Monotonicity of the Adelic horizon ladder: higher rung N1 < N2 yields a strictly larger scale
theorem adelic_rung_strict_mono (ellStar nu1 : ℝ) {N1 N2 : ℕ}
    (hell : 0 < ellStar) (hnu : 0 < nu1) (hlt : N1 < N2) :
    adelicRung ellStar nu1 N1 < adelicRung ellStar nu1 N2 := by
  unfold adelicRung alphaScale
  have harg : 0 < 2 * Real.pi / (3 * nu1) := by positivity
  have hgt : 1 < Real.exp (2 * Real.pi / (3 * nu1)) := Real.one_lt_exp_iff.mpr harg
  have hpow : (Real.exp (2 * Real.pi / (3 * nu1))) ^ N1 <
      (Real.exp (2 * Real.pi / (3 * nu1))) ^ N2 :=
    pow_lt_pow_right₀ hgt hlt
  exact mul_lt_mul_of_pos_left hpow hell

-- 10. For a sub-extremal Kerr black hole (M > 0, a^2 < M^2) and non-negative ell_*,
--     the QES island radius strictly exceeds the gravitational radius M
theorem qes_radius_exceeds_gravitational_radius (M a ellStar nu1 : ℝ)
    (hM : 0 < M) (hsub : a ^ 2 < M ^ 2) (hell : 0 ≤ ellStar) :
    M < kerrQESRadius M a ellStar nu1 := by
  unfold kerrQESRadius kerrRPlus
  have _ := hM
  have hsq : 0 < Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hsub)
  have hell_sq : 0 ≤ ellStar * Real.sqrt nu1 := mul_nonneg hell (Real.sqrt_nonneg nu1)
  linarith

-- 11. Rung zero of the Adelic scale ladder recovers the fundamental nonlocality length ell_*
theorem adelic_rung_zero (ellStar nu1 : ℝ) :
    adelicRung ellStar nu1 0 = ellStar := by
  unfold adelicRung
  rw [pow_zero, mul_one]

-- 12. Stepping one rung up the Adelic ladder multiplies the scale by alpha_scale
theorem adelic_rung_succ (ellStar nu1 : ℝ) (N : ℕ) :
    adelicRung ellStar nu1 (N + 1) = adelicRung ellStar nu1 N * alphaScale nu1 := by
  unfold adelicRung
  rw [pow_succ, mul_assoc]

-- 13. Additive composition of Adelic ladder rungs
theorem adelic_rung_add (ellStar nu1 : ℝ) (N1 N2 : ℕ) :
    adelicRung ellStar nu1 (N1 + N2) = adelicRung ellStar nu1 N1 * (alphaScale nu1) ^ N2 := by
  unfold adelicRung
  rw [pow_add, mul_assoc]

-- 14. For ell_* > 0 and 0 <= nu1 < nu2, increasing the spectral gap strictly increases r_QES
theorem qes_island_monotone_nu1 (M a ellStar nu1 nu2 : ℝ)
    (hell : 0 < ellStar) (hnu1 : 0 ≤ nu1) (hlt : nu1 < nu2) :
    kerrQESRadius M a ellStar nu1 < kerrQESRadius M a ellStar nu2 := by
  unfold kerrQESRadius
  have hsq : Real.sqrt nu1 < Real.sqrt nu2 := Real.sqrt_lt_sqrt hnu1 hlt
  have hmul : ellStar * Real.sqrt nu1 < ellStar * Real.sqrt nu2 :=
    mul_lt_mul_of_pos_left hsq hell
  linarith

-- 15. In the Schwarzschild (zero-spin) limit, r_QES simplifies to 2M + ell_* * sqrt(nu1)
theorem qes_island_schwarzschild_exact (M ellStar nu1 : ℝ) (hM : 0 ≤ M) :
    kerrQESRadius M 0 ellStar nu1 = 2 * M + ellStar * Real.sqrt nu1 := by
  unfold kerrQESRadius kerrRPlus
  rw [show M ^ 2 - (0 : ℝ) ^ 2 = M ^ 2 by ring, Real.sqrt_sq hM]
  ring

-- 16. In the extremal Kerr limit (a^2 = M^2), r_QES collapses to M + ell_* * sqrt(nu1)
theorem qes_island_extremal_exact (M a ellStar nu1 : ℝ) (hext : a ^ 2 = M ^ 2) :
    kerrQESRadius M a ellStar nu1 = M + ellStar * Real.sqrt nu1 := by
  unfold kerrQESRadius kerrRPlus
  rw [show M ^ 2 - a ^ 2 = 0 by linarith, Real.sqrt_zero, add_zero]

-- 17. The Kerr QES island radius is non-negative whenever M >= 0, a^2 <= M^2, and ell_* >= 0
theorem qes_island_nonneg (M a ellStar nu1 : ℝ)
    (hM : 0 ≤ M) (hsub : a ^ 2 ≤ M ^ 2) (hell : 0 ≤ ellStar) :
    0 ≤ kerrQESRadius M a ellStar nu1 := by
  unfold kerrQESRadius kerrRPlus
  have _ := hsub
  have hsq1 : 0 ≤ Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_nonneg _
  have hsq2 : 0 ≤ ellStar * Real.sqrt nu1 := mul_nonneg hell (Real.sqrt_nonneg nu1)
  linarith

-- 18. Exact rung-difference quotient on the Adelic scale ladder for N1 <= N2
theorem adelic_rung_ratio_diff (ellStar nu1 : ℝ) {N1 N2 : ℕ}
    (hell : ellStar ≠ 0) (hle : N1 ≤ N2) :
    adelicRung ellStar nu1 N2 / adelicRung ellStar nu1 N1 = (alphaScale nu1) ^ (N2 - N1) := by
  unfold adelicRung alphaScale
  have hexp_ne : Real.exp (2 * Real.pi / (3 * nu1)) ≠ 0 := Real.exp_ne_zero _
  have hden : ellStar * (Real.exp (2 * Real.pi / (3 * nu1))) ^ N1 ≠ 0 :=
    mul_ne_zero hell (pow_ne_zero N1 hexp_ne)
  rw [div_eq_iff hden]
  calc ellStar * (Real.exp (2 * Real.pi / (3 * nu1))) ^ N2
      = ellStar * (Real.exp (2 * Real.pi / (3 * nu1))) ^ ((N2 - N1) + N1) := by
          rw [Nat.sub_add_cancel hle]
    _ = ellStar * ((Real.exp (2 * Real.pi / (3 * nu1))) ^ (N2 - N1) *
          (Real.exp (2 * Real.pi / (3 * nu1))) ^ N1) := by
          rw [pow_add]
    _ = (Real.exp (2 * Real.pi / (3 * nu1))) ^ (N2 - N1) *
          (ellStar * (Real.exp (2 * Real.pi / (3 * nu1))) ^ N1) := by ring

-- 19. For any positive spectral gap nu1 > 0, alpha_scale > 1 and eps_scale lies strictly in (0, 1)
theorem alpha_gt_one_and_eps_unit_interval (nu1 : ℝ) (hnu : 0 < nu1) :
    1 < alphaScale nu1 ∧ 0 < epsScale nu1 ∧ epsScale nu1 < 1 := by
  unfold alphaScale epsScale
  have hpos : 0 < 2 * Real.pi / (3 * nu1) := by positivity
  have hneg : -2 * Real.pi / (3 * nu1) < 0 := by
    have h1 : -2 * Real.pi / (3 * nu1) = -(2 * Real.pi / (3 * nu1)) := by ring
    rw [h1]
    exact neg_lt_zero.mpr hpos
  exact ⟨Real.one_lt_exp_iff.mpr hpos, Real.exp_pos _, Real.exp_lt_one_iff.mpr hneg⟩

-- 20. Joint canonical closure bridging C26(D3h) nu1 = 0.48586307, ell_* = 6.0365e-31,
--     Kerr QES island offset (M = 1, a = 0.68), and the BAO (76) -> Cosmic Horizon (78) ladder
theorem adelic_qes_canonical_bridge_closure :
    let nu1 : ℝ := 0.48586307
    let ellStar : ℝ := 6.0365e-31
    let M : ℝ := 1
    let a : ℝ := 0.68
    kerrRPlus M a < kerrQESRadius M a ellStar nu1 ∧
      1 < alphaScale nu1 ∧
      0 < adelicRung ellStar nu1 76 ∧
      adelicRung ellStar nu1 76 < adelicRung ellStar nu1 78 := by
  intro nu1 ellStar M a
  have hnu : (0 : ℝ) < nu1 := by norm_num
  have hell : (0 : ℝ) < ellStar := by norm_num
  have hqes := qes_island_strictly_outside_horizon M a ellStar nu1 hell hnu
  obtain ⟨halpha, _, _⟩ := alpha_gt_one_and_eps_unit_interval nu1 hnu
  have hrung76 := adelic_rung_pos ellStar nu1 76 hell
  have hrung_lt := adelic_rung_strict_mono ellStar nu1 hell hnu (by decide : 76 < 78)
  exact ⟨hqes, halpha, hrung76, hrung_lt⟩

#print axioms qes_island_strictly_outside_horizon
#print axioms qes_island_shift_formula
#print axioms qes_island_monotone_ell
#print axioms cosmic_to_bao_rung_ratio_exact
#print axioms qes_offset_to_cosmic_horizon_ratio
#print axioms alpha_eps_reciprocal
#print axioms qes_radius_sub_extremal_bounds
#print axioms adelic_rung_pos
#print axioms adelic_rung_strict_mono
#print axioms qes_radius_exceeds_gravitational_radius
#print axioms adelic_rung_zero
#print axioms adelic_rung_succ
#print axioms adelic_rung_add
#print axioms qes_island_monotone_nu1
#print axioms qes_island_schwarzschild_exact
#print axioms qes_island_extremal_exact
#print axioms qes_island_nonneg
#print axioms adelic_rung_ratio_diff
#print axioms alpha_gt_one_and_eps_unit_interval
#print axioms adelic_qes_canonical_bridge_closure

end UHFT.AdelicQESHorizonBridge20
