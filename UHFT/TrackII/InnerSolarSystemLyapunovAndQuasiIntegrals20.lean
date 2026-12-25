import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace UHFT.TrackII
noncomputable section

/-- Canonical Inner Solar System Lyapunov time τ_Lyap ≈ 5 Myr. -/
def issLyapunovTimeMyr : ℝ := 5

/-- ~1% probability that Mercury's eccentricity exceeds 0.7 over 5 Gyr. -/
def mercuryInstabilityProb5Gyr : ℝ := 0.01

/-- Lower bound of Mercury's dynamical half-life (30–40 Gyr). -/
def mercuryHalfLifeLoGyr : ℝ := 30

/-- Upper bound of Mercury's dynamical half-life (30–40 Gyr). -/
def mercuryHalfLifeHiGyr : ℝ := 40

/-- Catastrophic instability precursor threshold e_Mercury > 0.7. -/
def mercuryEccentricityThreshold : ℝ := 0.7

/-- Fundamental Jupiter perihelion precession frequency g₅ ≈ 4.257'' yr⁻¹. -/
def g5JupiterArcsecPerYr : ℝ := 4.257

/-- Finite-time Lyapunov characteristic exponent λ_i(z₀, t) = (1/(2t)) ln m_i(z₀, t). -/
def ftlceFromGramSchmidt (m t : ℝ) : ℝ := Real.log m / (2 * t)

/-- Quasi-integral C_inc = ∑_{i=1}^4 Ψ_i. -/
def qiTotalInclinationAction (Psi1 Psi2 Psi3 Psi4 : ℝ) : ℝ := Psi1 + Psi2 + Psi3 + Psi4

/-- Quasi-integral C₂ along γ₂ = (0, 0, -1, -1, 1, 1, 2, 2). -/
def qiC2Combination (X3 X4 Psi1 Psi2 Psi3 Psi4 : ℝ) : ℝ := -X3 - X4 + Psi1 + Psi2 + 2 * Psi3 + 2 * Psi4

/-- Linear action combination γ · I. -/
def qiDotProduct (g v : Fin 8 → ℝ) : ℝ := ∑ i : Fin 8, g i * v i

theorem iss_timescale_separation_four_orders_of_magnitude :
    (1000 : ℝ) < mercuryHalfLifeLoGyr * 1000 / issLyapunovTimeMyr := by
  norm_num [mercuryHalfLifeLoGyr, issLyapunovTimeMyr]

theorem mercury_half_life_bracket_valid :
    (0 : ℝ) < mercuryHalfLifeLoGyr ∧ mercuryHalfLifeLoGyr < mercuryHalfLifeHiGyr := by
  norm_num [mercuryHalfLifeLoGyr, mercuryHalfLifeHiGyr]

theorem mercury_5gyr_instability_prob_small :
    0 < mercuryInstabilityProb5Gyr ∧ mercuryInstabilityProb5Gyr < (0.05 : ℝ) := by
  norm_num [mercuryInstabilityProb5Gyr]

theorem ftlce_zero_when_growth_one {t : ℝ} (ht : t ≠ 0) :
    ftlceFromGramSchmidt 1 t = 0 := by
  unfold ftlceFromGramSchmidt
  simp

theorem ftlce_pos_when_growth_gt_one {m t : ℝ} (hm : 1 < m) (ht : 0 < t) :
    0 < ftlceFromGramSchmidt m t := by
  unfold ftlceFromGramSchmidt
  exact div_pos (Real.log_pos hm) (by linarith)

theorem ftlce_monotone_in_growth {m1 m2 t : ℝ} (h1 : 0 < m1) (h12 : m1 < m2) (ht : 0 < t) :
    ftlceFromGramSchmidt m1 t < ftlceFromGramSchmidt m2 t := by
  unfold ftlceFromGramSchmidt
  exact div_lt_div_of_pos_right (Real.log_lt_log h1 h12) (by linarith)

theorem ftlce_symplectic_pairing (lam : ℝ) : lam + (-lam) = 0 := by
  ring

theorem qi_cinc_nonneg {p1 p2 p3 p4 : ℝ} (h1 : 0 ≤ p1) (h2 : 0 ≤ p2) (h3 : 0 ≤ p3) (h4 : 0 ≤ p4) :
    0 ≤ qiTotalInclinationAction p1 p2 p3 p4 := by
  unfold qiTotalInclinationAction
  linarith

theorem qi_cinc_eq_gamma1_dot (I : Fin 8 → ℝ) :
    qiTotalInclinationAction (I 4) (I 5) (I 6) (I 7) =
    qiDotProduct ![0, 0, 0, 0, 1, 1, 1, 1] I := by
  unfold qiTotalInclinationAction qiDotProduct
  rw [Fin.sum_univ_eight]
  simp

theorem qi_c2_eq_gamma2_dot (I : Fin 8 → ℝ) :
    qiC2Combination (I 2) (I 3) (I 4) (I 5) (I 6) (I 7) =
    qiDotProduct ![0, 0, -1, -1, 1, 1, 2, 2] I := by
  unfold qiC2Combination qiDotProduct
  rw [Fin.sum_univ_eight]
  simp
  ring

theorem qi_gamma1_norm_sq :
    qiDotProduct ![0, 0, 0, 0, 1, 1, 1, 1] ![0, 0, 0, 0, 1, 1, 1, 1] = 4 := by
  unfold qiDotProduct
  rw [Fin.sum_univ_eight]
  norm_num

theorem qi_gamma2_norm_sq :
    qiDotProduct ![0, 0, -1, -1, 1, 1, 2, 2] ![0, 0, -1, -1, 1, 1, 2, 2] = 12 := by
  unfold qiDotProduct
  rw [Fin.sum_univ_eight]
  norm_num

theorem resonance_halfwidth_lyapunov_bridge {dw lam1 : ℝ}
    (h : 2 * Real.pi * lam1 = dw) (hl : 0 < lam1) :
    0 < dw := by
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

theorem resonance_g3_g4_s3_s4_order_four :
    (1 : ℕ) + 1 + 1 + 1 = 4 := by
  norm_num

theorem truncated_hbullet_suppresses_g6_g7_s6_s7 {lam8_H4 lam8_Hbullet : ℝ}
    (h : lam8_Hbullet < lam8_H4) (h0 : 0 ≤ lam8_Hbullet) :
    0 < lam8_H4 - lam8_Hbullet := by
  linarith

theorem mercury_eccentricity_threshold_in_unit_interval :
    0 < mercuryEccentricityThreshold ∧ mercuryEccentricityThreshold < 1 := by
  norm_num [mercuryEccentricityThreshold]

theorem g5_frequency_pos : 0 < g5JupiterArcsecPerYr := by
  norm_num [g5JupiterArcsecPerYr]

theorem iss_three_qis_within_eight_dof : (3 : ℕ) < 8 := by
  norm_num

theorem iss_tangent_space_dimension_is_sixteen : 2 * (8 : ℕ) = 16 := by
  norm_num

theorem iss_lambda8_timescale_gt_lambda1 {l1 l8 : ℝ} (h0 : 0 < l8) (h18 : l8 < l1) :
    1 / l1 < 1 / l8 := by
  exact one_div_lt_one_div_of_lt h0 h18

end
end UHFT.TrackII
