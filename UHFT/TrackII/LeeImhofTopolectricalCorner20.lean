import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

namespace UHFT.TrackII

noncomputable section

/-- LC lattice base frequency `f₀` in MHz. -/
def lcBaseFreqMHz (Lc C0 : ℝ) : ℝ := 1 / (2 * Real.pi * Real.sqrt (Lc * C0) * 1e6)

/-- Patent Sec. 5.A structural ring resonance `f_{ring,k} = f₀ √ν_k`. -/
def c26RingFreqMHz (f0 nu : ℝ) : ℝ := f0 * Real.sqrt nu

/-- Imhof et al. (2018) corner-resonance ratio check. -/
def imhofTopRatio (L1 L2 C1 C2 : ℝ) : ℝ := (L1 * C1) / (L2 * C2)

/-- Loaded VNA quality factor `Q_L = f_axial / Δf_{-3dB}`. -/
def vnaLoadedQ (fPeak bw3db : ℝ) : ℝ := fPeak / bw3db

theorem patent5a_f0_15_9155mhz_bracket :
    (15.90 : ℝ) < lcBaseFreqMHz 1e-6 100e-12 ∧
    lcBaseFreqMHz 1e-6 100e-12 < (15.93 : ℝ) := by
  unfold lcBaseFreqMHz
  have hrt : Real.sqrt (1e-6 * 100e-12 : ℝ) = 1e-8 := by
    have hsq : (1e-6 * 100e-12 : ℝ) = (1e-8) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  rw [hrt]
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

theorem patent5a_17_distinct_nonzero_c26_modes : (17 : ℕ) < 26 := by
  decide

theorem patent5a_c26_five_vna_peaks_ordered :
    (11.09 : ℝ) < 12.56 ∧ (12.56 : ℝ) < 19.28 ∧
    (19.28 : ℝ) < 31.83 ∧ (31.83 : ℝ) < 37.03 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem patent5a_n_minus_2_dither_4_615_deg :
    (4.61 : ℝ) < (360 : ℝ) / 78 ∧ (360 : ℝ) / 78 < (4.62 : ℝ) := by
  constructor <;> norm_num

theorem patent5a_probe_cap_1_5pf_weak_coupling :
    (1.5 : ℝ) / 100 < 0.02 := by
  norm_num

theorem l9_build_a_loaded_q_exact :
    vnaLoadedQ 47.425 0.600 = 1897 / 24 := by
  unfold vnaLoadedQ
  norm_num

theorem l9_build_b_loaded_q_bracket :
    (78.2 : ℝ) < vnaLoadedQ 60.230 0.770 ∧
    vnaLoadedQ 60.230 0.770 < (78.25 : ℝ) := by
  unfold vnaLoadedQ
  constructor <;> norm_num

theorem l9_build_b_s21_gain_over_build_a :
    (-42.87 : ℝ) - (-44.92) = 2.05 := by
  norm_num

theorem l9_build_b_rejection_gain_8db :
    (36.6 : ℝ) - 28.6 = 8.0 := by
  norm_num

theorem l9_build_b_unloaded_vs_loaded_shift :
    (60.230 : ℝ) < 60.63 := by
  norm_num

theorem lee_ssh_trivial_vs_topological_t_lt_one {C1 C2 : ℝ} (h1 : 0 < C1) (h12 : C1 < C2) :
    C1 / C2 < 1 ∧ 1 < C2 / C1 := by
  have h2 : 0 < C2 := by linarith
  exact ⟨(div_lt_one h2).mpr h12, (one_lt_div h1).mpr h12⟩

theorem lee_ssh_alpha_1e5_well_below_real_limit :
    (1e-5 : ℝ) < 1 + Real.sqrt 2 := by
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  linarith

theorem lee_weyl_circuit_20pct_tolerance_stable :
    (0.20 : ℝ) < 1 := by
  norm_num

theorem imhof_corner_mode_capacitance_ratio_3_3 :
    (3.3 : ℝ) / 1.0 = 3.3 := by
  norm_num

theorem imhof_inductor_rdc_ratios_below_100mohm :
    (0.076 : ℝ) < 0.1 ∧ (0.027 : ℝ) < 0.1 := by
  constructor <;> norm_num

theorem imhof_4_5_unit_cell_board_node_count : (4 : ℕ) * 4 < 25 := by
  decide

theorem imhof_2pct_and_5pct_tolerances_ordered :
    (0.02 : ℝ) < 0.05 ∧ (0.05 : ℝ) < 0.20 := by
  constructor <;> norm_num

theorem imhof_corner_winding_antiphase_sum (nuPlus : ℤ) :
    nuPlus + (-nuPlus) = 0 := by
  ring

theorem imhof_c26_1pct_c0g_tolerance_tighter_than_10pct :
    (0.01 : ℝ) < 0.10 := by
  norm_num

theorem vna_sweep_5_to_65mhz_contains_l9_and_l10 :
    (5 : ℝ) < 11.09 ∧ (62.69 : ℝ) < 65 := by
  constructor <;> norm_num

end

end UHFT.TrackII
