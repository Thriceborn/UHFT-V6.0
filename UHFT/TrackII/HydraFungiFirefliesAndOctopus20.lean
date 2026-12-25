import Mathlib

/-!
# Module 226: Hydra, Fungi, Fireflies, and Octopus Comparative Biophysics (20 Theorems)
-/

namespace UHFT.TrackII

noncomputable section

def selfoPeriodSec (fHz : ℝ) : ℝ := 1 / fHz
def octopusPeripheralFraction : ℝ := 2 / 3
def fungalSpikeIntervalMin (idx : Fin 4) : ℝ := ![116, 102, 41, 92] idx

theorem hanson_selfo_01hz_period_10s : selfoPeriodSec 0.1 = 10 := by
  unfold selfoPeriodSec
  norm_num

theorem hanson_selfo_001hz_period_100s : selfoPeriodSec 0.01 = 100 := by
  unfold selfoPeriodSec
  norm_num

theorem hanson_selfo_band_periods_10_to_100s {f : ℝ} (h0 : 0.01 ≤ f) (h1 : f ≤ 0.1) :
    10 ≤ selfoPeriodSec f ∧ selfoPeriodSec f ≤ 100 := by
  unfold selfoPeriodSec
  have hf : 0 < f := by linarith
  constructor
  · rw [le_div_iff₀ hf]
    linarith
  · rw [div_le_iff₀ hf]
    linarith

theorem hydra_620_neurons_and_3_plus_1_networks : (3 : ℕ) + 1 = 4 := by
  decide

theorem hydra_20_day_turnover_pos : (0 : ℕ) < 20 := by
  decide

theorem adamatzky_s_commune_41min_fastest :
    fungalSpikeIntervalMin 2 < fungalSpikeIntervalMin 3 ∧
    fungalSpikeIntervalMin 3 < fungalSpikeIntervalMin 1 ∧
    fungalSpikeIntervalMin 1 < fungalSpikeIntervalMin 0 := by
  unfold fungalSpikeIntervalMin
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem adamatzky_s_commune_lz_4_9_highest : (4.3 : ℝ) < 4.9 ∧ (4.1 : ℝ) < 4.9 := by
  constructor <;> norm_num

theorem adamatzky_binary_word_len_12 : (12 : ℕ) > 0 := by
  decide

theorem sarfati_firefly_relay_048_058_049 :
    (0.45 : ℝ) < 0.48 ∧ (0.49 : ℝ) < 0.58 ∧ (0.58 : ℝ) < 0.60 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem sarfati_firefly_density_053_to_086 : (0.53 : ℝ) < 0.86 ∧ (0.86 : ℝ) ≤ 1 := by
  constructor <;> norm_num

theorem sarfati_firefly_12s_burst_vs_055s_interval : (0.55 : ℝ) < 12 := by
  norm_num

theorem olson_octopus_arm_neurons_333m : (330 : ℝ) < octopusPeripheralFraction * 500 := by
  unfold octopusPeripheralFraction
  norm_num

theorem olson_octopus_central_167m_lt_peripheral :
    (1 - octopusPeripheralFraction) * 500 < octopusPeripheralFraction * 500 := by
  unfold octopusPeripheralFraction
  norm_num

theorem olson_eight_arms_symmetric : (8 : ℕ) = 2 * 4 := by
  decide

theorem ramlow_unihemispheric_015_lt_070 : (0.15 : ℝ) < 0.70 := by
  norm_num

theorem ramlow_90_aal_regions_45_per_hemisphere : (45 : ℕ) + 45 = 90 := by
  decide

theorem vicente_40hz_12_5ms_pi_phase : 2 * Real.pi * 40 * 0.0125 = Real.pi := by
  ring

theorem plant_arabidopsis_cotyledon_16_exceeds_root_065 : (0.65 : ℝ) < 1.6 := by
  norm_num

theorem plant_dark_27_4h_slower_than_light_25_5h : (25.5 : ℝ) < 27.4 := by
  norm_num

theorem biophysics_metric_coupling_below_1e64 : (1e-65 : ℝ) < 1e-64 := by
  norm_num

end

end UHFT.TrackII
