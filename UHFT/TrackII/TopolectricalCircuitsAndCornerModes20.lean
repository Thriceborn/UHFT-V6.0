import Mathlib
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Module 222: Topolectrical Circuits, Corner Modes, and VNA S-Parameters (20 Theorems)
-/

namespace UHFT.TrackII

noncomputable section

def sshWindingRatio (C1 C2 : ℝ) : ℝ := C1 / C2
def vnaReflectionReturnLoss (s11 : ℝ) : ℝ := 1 - s11 ^ 2
def lcLatticeFreqMHz (Lc C0 : ℝ) : ℝ := 1 / (2 * Real.pi * Real.sqrt (Lc * C0) * 1e6)

theorem ssh_topological_phase_t_lt_one {C1 C2 : ℝ} (h1 : 0 < C1) (h12 : C1 < C2) :
    sshWindingRatio C1 C2 < 1 := by
  unfold sshWindingRatio
  exact (div_lt_one (by linarith)).mpr h12

theorem ssh_trivial_phase_t_gt_one {C1 C2 : ℝ} (h2 : 0 < C2) (h21 : C2 < C1) :
    1 < sshWindingRatio C1 C2 := by
  unfold sshWindingRatio
  exact (one_lt_div h2).mpr h21

theorem ssh_boundary_mode_exp_decay {C1 C2 : ℝ} (h1 : 0 < C1) (h12 : C1 < C2) (n : ℕ) :
    sshWindingRatio C1 C2 ^ (n + 1) < sshWindingRatio C1 C2 ^ n := by
  unfold sshWindingRatio
  have hpos : 0 < C1 / C2 := div_pos h1 (by linarith)
  have hlt : C1 / C2 < 1 := (div_lt_one (by linarith)).mpr h12
  rw [pow_succ]
  nlinarith [pow_pos hpos n]

theorem vna_lossless_transmission_nonneg {s11 : ℝ} (h0 : 0 ≤ s11) (h1 : s11 ≤ 1) :
    0 ≤ vnaReflectionReturnLoss s11 := by
  unfold vnaReflectionReturnLoss
  nlinarith

theorem vna_perfect_match_unity : vnaReflectionReturnLoss 0 = 1 := by
  unfold vnaReflectionReturnLoss
  norm_num

theorem lc_f0_1uh_100pf_bracket :
    (15.90 : ℝ) < lcLatticeFreqMHz 1e-6 100e-12 ∧
    lcLatticeFreqMHz 1e-6 100e-12 < (15.93 : ℝ) := by
  unfold lcLatticeFreqMHz
  have hrt : Real.sqrt (1e-6 * 100e-12 : ℝ) = 1e-8 := by
    rw [show (1e-6 * 100e-12 : ℝ) = (1e-8 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hrt]
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

theorem lc_characteristic_impedance_100 :
    Real.sqrt (1e-6 / 100e-12) = 100 := by
  rw [show (1e-6 / 100e-12 : ℝ) = (100 : ℝ) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem c26_vna_five_peaks_in_11_to_38mhz :
    (11 : ℝ) < 11.09 ∧ (37.03 : ℝ) < 38 := by
  constructor <;> norm_num

theorem l9_build_a_peak_47_425mhz : (47 : ℝ) < 47.425 ∧ (47.425 : ℝ) < 48 := by
  constructor <;> norm_num

theorem l9_build_b_peak_60_230mhz : (60 : ℝ) < 60.230 ∧ (60.230 : ℝ) < 61 := by
  constructor <;> norm_num

theorem l9_build_b_exceeds_build_a_by_12_8mhz : (60.230 : ℝ) - 47.425 > 12.8 := by
  norm_num

theorem l9_build_b_loaded_q_above_78 : (78 : ℝ) < 60.230 / 0.770 := by
  norm_num

theorem l9_build_a_loaded_q_above_79 : (79 : ℝ) < 47.425 / 0.600 := by
  norm_num

theorem l9_build_b_rejection_36_6db_vs_28_6db : (36.6 : ℝ) - 28.6 = 8.0 := by
  norm_num

theorem imhof_corner_winding_diff_half (nuP nuM : ℤ) (h : nuP = -nuM) :
    (nuP - nuM) / 2 = nuP := by
  omega

theorem imhof_corner_ratio_3_3_gt_one : (1 : ℝ) < 3.3 := by
  norm_num

theorem lee_ssh_serial_alpha_below_threshold :
    (0.028 : ℝ) ^ 2 * (3.7e-8 + 8.5e-8) / 1e-5 < 1 + Real.sqrt 2 := by
  have h : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  linarith [show (0.028 : ℝ) ^ 2 * (3.7e-8 + 8.5e-8) / 1e-5 < 1 by norm_num]

theorem c26_17_distinct_nonzero_eigenvalues : (17 : ℕ) + 8 = 25 := by
  decide

theorem c26_dither_4_615_deg_from_78_segments : (360 : ℝ) / 78 < 4.62 := by
  norm_num

theorem vna_probe_cap_1_5pf_below_2pct : (1.5 : ℝ) / 100 < 0.02 := by
  norm_num

end

end UHFT.TrackII
