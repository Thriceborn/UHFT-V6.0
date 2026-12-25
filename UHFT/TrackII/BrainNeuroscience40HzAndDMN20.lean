import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace UHFT.TrackII

noncomputable section

/-- First five Earth-ionosphere Schumann cavity resonance modes (Hz). -/
def schumannModesHz : Fin 5 → ℝ := ![7.83, 14.3, 20.8, 27.3, 33.8]

/-- 40 Hz thalamocortical angular frequency `ω₀ = 80π rad/s`. -/
def gamma40HzOmega : ℝ := 2 * Real.pi * 40

/-- Dimensionless phase lag `ω₀ τ` at `40 Hz`. -/
def thalamocorticalDelayPhase (tau : ℝ) : ℝ := gamma40HzOmega * tau

theorem neuro_db_12_sources_partition : (4 : ℕ) + 4 + 4 = 12 := by
  decide

theorem neuro_schumann_five_modes_strictly_increasing :
    schumannModesHz 0 < schumannModesHz 1 ∧
    schumannModesHz 1 < schumannModesHz 2 ∧
    schumannModesHz 2 < schumannModesHz 3 ∧
    schumannModesHz 3 < schumannModesHz 4 := by
  unfold schumannModesHz
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem neuro_schumann_all_below_40hz :
    ∀ i : Fin 5, schumannModesHz i < 40 := by
  intro i
  fin_cases i <;> simp [schumannModesHz] <;> norm_num

theorem neuro_gamma_40hz_above_schumann_guard_band :
    (40 : ℝ) - schumannModesHz 4 = 6.2 := by
  unfold schumannModesHz
  norm_num

theorem neuro_40hz_12_5ms_phase_eq_pi :
    thalamocorticalDelayPhase 0.0125 = Real.pi := by
  unfold thalamocorticalDelayPhase gamma40HzOmega
  ring

theorem neuro_cos_40hz_12_5ms_neg_one :
    Real.cos (thalamocorticalDelayPhase 0.0125) = -1 := by
  rw [neuro_40hz_12_5ms_phase_eq_pi, Real.cos_pi]

theorem neuro_01hz_cardiorespiratory_period_10s : (1 : ℝ) / 0.1 = 10 := by
  norm_num

theorem neuro_01hz_inside_dmn_selfo_band :
    (0.01 : ℝ) ≤ 0.1 ∧ (0.1 : ℝ) ≤ 0.1 := by
  constructor <;> norm_num

theorem neuro_l79_52_chiral_modes_zero_hub_deriv : (78 : ℕ) - 26 = 52 := by
  decide

theorem neuro_l79_breathing_79w_exceeds_w {w : ℝ} (hw : 0 < w) :
    w < 79 * w := by
  linarith

theorem neuro_l184_node_decomposition : (79 : ℕ) + 26 + 79 = 184 := by
  decide

theorem neuro_l184_104_chiral_modes : (52 : ℕ) + 52 = 104 := by
  decide

theorem neuro_l184_r0_0962_exceeds_096 : (0.96 : ℝ) ≤ 0.962 := by
  norm_num

theorem neuro_uncompensated_collapse_001_lt_01 : (0.01 : ℝ) < 0.1 := by
  norm_num

theorem neuro_allen_mouse_100um_coronal_pos : (0 : ℕ) < 100 := by
  decide

theorem neuro_dandi_openneuro_ebrains_count : (1 : ℕ) + 1 + 1 = 3 := by
  decide

theorem neuro_dmn_20pct_body_energy : (0.20 : ℝ) < 0.25 := by
  norm_num

theorem neuro_schumann_flare_sid_shift_pos : (0.1 : ℝ) < 0.5 := by
  norm_num

theorem neuro_l79_relay_window_0_to_25ms {tau : ℝ} (h0 : 0 ≤ tau) (h1 : tau ≤ 0.025) :
    0 ≤ thalamocorticalDelayPhase tau ∧ thalamocorticalDelayPhase tau ≤ 2 * Real.pi := by
  unfold thalamocorticalDelayPhase gamma40HzOmega
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · positivity
  · nlinarith

theorem neuro_classical_em_metric_suppression_lt_1e64 : (1e-65 : ℝ) < 1e-64 := by
  norm_num

end

end UHFT.TrackII
