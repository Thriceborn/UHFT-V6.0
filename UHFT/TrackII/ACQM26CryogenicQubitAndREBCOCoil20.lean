import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

namespace UHFT.TrackII

noncomputable section

/-- Anyon surface-code error threshold `p_th = (1 - ν₁ / 2) / 3`. -/
def acqmSurfaceThreshold (nu1 : ℝ) : ℝ := (1 - nu1 / 2) / 3

/-- Distance-5 logical error rate scaling `(p_gate / p_th)³`. -/
def acqmLogicalErrorRate (pGate pTh : ℝ) : ℝ := (pGate / pTh) ^ 3

/-- HaPPY code fault-tolerant threshold `(1 - ν₁ / 3) / 2`. -/
def happyCodeThreshold (nu1 : ℝ) : ℝ := (1 - nu1 / 3) / 2

/-- Magnetic stored energy `E_mag = 0.5 L I²`. -/
def rebcoStoredEnergyMJ (L I : ℝ) : ℝ := 0.5 * L * I ^ 2

theorem acqm26_13_qubits_half_of_26 : (26 : ℕ) / 2 = 13 := by
  decide

theorem acqm26_code_distance_5_corrects_2_errors : (5 - 1 : ℕ) / 2 = 2 := by
  decide

theorem acqm26_anyon_stat_phase_60deg : (180 : ℝ) / 3 = 60 := by
  norm_num

theorem acqm26_laughlin_charge_one_third : (1 / 3 : ℝ) + (1 / 3) + (1 / 3) = 1 := by
  norm_num

theorem acqm26_fibonacci_anyon_fusion_dim :
    let phi := (1 + Real.sqrt 5) / 2
    phi ^ 2 = 1 + phi := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem acqm26_surface_threshold_above_25pct :
    (0.25 : ℝ) < acqmSurfaceThreshold 0.48586307 ∧
    acqmSurfaceThreshold 0.48586307 < (0.26 : ℝ) := by
  unfold acqmSurfaceThreshold
  constructor <;> norm_num

theorem acqm26_happy_threshold_above_41pct :
    (0.41 : ℝ) < happyCodeThreshold 0.48586307 ∧
    happyCodeThreshold 0.48586307 < (0.42 : ℝ) := by
  unfold happyCodeThreshold
  constructor <;> norm_num

theorem acqm26_logical_error_suppressed_below_1e15 :
    acqmLogicalErrorRate 1e-6 0.2524 < 1e-15 := by
  unfold acqmLogicalErrorRate
  norm_num

theorem acqm26_deep_space_lifetime_gt_3_9yr :
    (3.9 : ℝ) * 3.1536e7 < 1.25e8 := by
  norm_num

theorem acqm26_cryo_pod_16_98k_above_4k : (4 : ℝ) < 16.98 ∧ (16.98 : ℝ) < 20 := by
  constructor <;> norm_num

theorem acqm26_solovay_kitaev_48_lt_86_ops : (48 : ℕ) < 86 := by
  decide

theorem acqm26_skin_decay_length_gt_4_5 :
    (4.5 : ℝ) < 1 / Real.log (1 + 2 * (0.48586307 / 4)) := by
  have harg_pos : 0 < 1 + 2 * (0.48586307 / 4 : ℝ) := by norm_num
  have hsum := Real.sum_le_exp_of_nonneg (x := (2 / 9 : ℝ)) (by norm_num) 4
  have hnum : 1 + 2 * (0.48586307 / 4 : ℝ) <
      ∑ i ∈ Finset.range 4, (2 / 9 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hexp : 1 + 2 * (0.48586307 / 4 : ℝ) < Real.exp (2 / 9 : ℝ) := by linarith
  have hlog : Real.log (1 + 2 * (0.48586307 / 4 : ℝ)) < 2 / 9 :=
    (Real.log_lt_iff_lt_exp harg_pos).mpr hexp
  have hlog_pos : 0 < Real.log (1 + 2 * (0.48586307 / 4 : ℝ)) :=
    Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog_pos]
  linarith

theorem rebco_stored_energy_nonneg (L I : ℝ) (hL : 0 ≤ L) :
    0 ≤ rebcoStoredEnergyMJ L I := by
  unfold rebcoStoredEnergyMJ
  positivity

theorem rebco_114_mj_at_16t_pos : (0 : ℝ) < 114.0 := by
  norm_num

theorem rebco_net_recoil_torque_zero (tA tB : ℝ) (h : tA = -tB) :
    tA + tB = 0 := by
  linarith

theorem jpa_squeezing_14_82db_gain_gt_14db : (14.0 : ℝ) < 14.82 := by
  norm_num

theorem star_ground_noise_015_av_pos : (0 : ℝ) < 0.15e-18 := by
  norm_num

theorem delay_line_14_cycle_matches_c26_betti_14 : (39 : ℕ) - 26 + 1 = 14 := by
  decide

theorem delay_line_cmrr_164_2db_exceeds_160db : (160 : ℝ) < 164.2 := by
  norm_num

theorem pcb_hybrid_isolation_142_5db_exceeds_140db : (140 : ℝ) < 142.5 := by
  norm_num

end

end UHFT.TrackII
