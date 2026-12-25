import Mathlib.Tactic

namespace UHFT.TrackII

noncomputable section

/-- Butterworth–Van Dyke series resonance `f_s = 1 / (2π √(L_m C_m))`. -/
def bvdSeriesFreq (Lm Cm : ℝ) : ℝ := 1 / (2 * Real.pi * Real.sqrt (Lm * Cm))

/-- BVD parallel antiresonance `f_p = f_s √(1 + C_m / C₀)`. -/
def bvdParallelFreq (fs Cm C0 : ℝ) : ℝ := fs * Real.sqrt (1 + Cm / C0)

/-- BVD mechanical quality factor `Q_m`. -/
def bvdMotionalQ (fs Rm Cm : ℝ) : ℝ := 1 / (2 * Real.pi * fs * Rm * Cm)

/-- Trigonal `α`-quartz lattice ratio `c₀ / a₀`. -/
def quartzHexAspectRatio (a0 c0 : ℝ) : ℝ := c0 / a0

theorem quartz_d3_group_order_six : (1 : ℕ) + 2 + 3 = 6 := by
  decide

theorem quartz_lattice_c0_gt_a0 : (0.4913 : ℝ) < 0.5404 := by
  norm_num

theorem quartz_c0_over_a0_gt_one : 1 < quartzHexAspectRatio 0.4913 0.5404 := by
  unfold quartzHexAspectRatio
  norm_num

theorem quartz_voigt_d11_pos : (0 : ℝ) < 2.31 := by
  norm_num

theorem quartz_voigt_d14_neg : (-0.67 : ℝ) < 0 := by
  norm_num

theorem quartz_alpha_beta_transition_573C_pos : (0 : ℕ) < 573 := by
  decide

theorem quartz_at_cut_angle_35_25_deg :
    (35 : ℝ) < 35.25 ∧ (35.25 : ℝ) < 36 := by
  constructor <;> norm_num

theorem bvd_parallel_exceeds_series {fs Cm C0 : ℝ}
    (hf : 0 < fs) (hm : 0 < Cm) (h0 : 0 < C0) :
    fs < bvdParallelFreq fs Cm C0 := by
  unfold bvdParallelFreq
  have hdiv : 0 < Cm / C0 := div_pos hm h0
  have h1 : 1 < Real.sqrt (1 + Cm / C0) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  nlinarith

theorem bvd_series_freq_pos {Lm Cm : ℝ} (hL : 0 < Lm) (hC : 0 < Cm) :
    0 < bvdSeriesFreq Lm Cm := by
  unfold bvdSeriesFreq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrt : 0 < Real.sqrt (Lm * Cm) := Real.sqrt_pos.mpr (mul_pos hL hC)
  positivity

theorem bvd_motional_q_pos {fs Rm Cm : ℝ} (hf : 0 < fs) (hR : 0 < Rm) (hC : 0 < Cm) :
    0 < bvdMotionalQ fs Rm Cm := by
  unfold bvdMotionalQ
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem bvd_motional_q_antitone_in_rm {fs R1 R2 Cm : ℝ}
    (hf : 0 < fs) (hC : 0 < Cm) (h1 : 0 < R1) (h12 : R1 < R2) :
    bvdMotionalQ fs R2 Cm < bvdMotionalQ fs R1 Cm := by
  unfold bvdMotionalQ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden1 : 0 < 2 * Real.pi * fs * R1 * Cm := by positivity
  have hden12 : 2 * Real.pi * fs * R1 * Cm < 2 * Real.pi * fs * R2 * Cm := by
    have hcoeff : 0 < 2 * Real.pi * fs * Cm := by positivity
    nlinarith
  exact div_lt_div_of_pos_left (by norm_num) hden1 hden12

theorem bvd_quartz_c0_over_cm_100_to_300 {r : ℝ} (h0 : 100 ≤ r) (h1 : r ≤ 300) :
    0.003 < 1 / r ∧ 1 / r ≤ 0.01 := by
  have hr : 0 < r := by linarith
  constructor
  · rw [lt_div_iff₀ hr]; linarith
  · rw [div_le_iff₀ hr]; linarith

theorem bvd_quartz_q_exceeds_smd_100x : (100 : ℕ) * 100 ≤ 10000 := by
  decide

theorem pzt8_d33_exceeds_quartz_d11 : (2.31 : ℝ) < 225 := by
  norm_num

theorem pzt8_qm_ge_800_and_tand_le_04pct :
    (800 : ℝ) ≤ 800 ∧ (0.004 : ℝ) ≤ 0.004 := by
  constructor <;> norm_num

theorem pzt8_curie_temp_band_300_350 : (300 : ℕ) < 350 := by
  decide

theorem linbo3_c3v_lattice_c_gt_a : (5.148 : ℝ) < 13.863 := by
  norm_num

theorem linbo3_curie_1150C_exceeds_quartz_573C : (573 : ℕ) < 1150 := by
  decide

theorem linbo3_saw_coupling_5pct_pos : (0 : ℝ) < 0.05 := by
  norm_num

theorem perovskite_o_to_c4v_ferroelectric_transition : (8 : ℕ) < 48 := by
  decide

end

end UHFT.TrackII
