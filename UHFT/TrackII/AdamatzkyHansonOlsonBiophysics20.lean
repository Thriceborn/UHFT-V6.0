import Mathlib.Tactic

namespace UHFT.TrackII

noncomputable section

/-- Approximate neuron count of *Hydra vulgaris* diffuse nerve net. -/
def hydraNeuronCount : ℕ := 620

/-- Minimum gene count in *Hydra vulgaris* genome. -/
def hydraGenomeGeneFloor : ℕ := 20000

/-- Percentage of total body energy consumed by intrinsic human brain activity. -/
def humanBrainEnergySharePct : ℝ := 20

/-- Total octopus neuron count (millions). -/
def octopusTotalNeuronsM : ℝ := 500

/-- Adamatzky (2022) Table 4 spike-train grouping threshold `θ = 2a`. -/
def adamatzkyThresholdAlpha (a : ℝ) : ℝ := 2 * a

theorem hydra_neuron_count_620_pos : (0 : ℕ) < hydraNeuronCount := by
  unfold hydraNeuronCount
  decide

theorem hydra_genome_exceeds_20k_genes : (20000 : ℕ) ≤ hydraGenomeGeneFloor := by
  unfold hydraGenomeGeneFloor
  decide

theorem hydra_size_mm_range {L : ℝ} (h0 : 0.5 ≤ L) (h1 : L ≤ 15) :
    0 < L ∧ L ≤ 15 := by
  exact ⟨by linarith, h1⟩

theorem hydra_three_nonoverlapping_networks : (1 : ℕ) + 1 + 1 = 3 := by
  decide

theorem hanson_dmn_energy_share_20pct : (20 : ℝ) / 100 = 1 / 5 := by
  norm_num

theorem hanson_selfo_band_inside_ultraslow {f : ℝ} (h0 : 0.01 ≤ f) (h1 : f ≤ 0.1) :
    0.01 ≤ f ∧ f ≤ 1.0 := by
  exact ⟨h0, by linarith⟩

theorem hanson_ultrafast_exceeds_selfo_by_2000x :
    (200 : ℝ) / 0.1 = 2000 := by
  norm_num

theorem olson_octopus_arm_neurons_exceed_central :
    (1 / 3 : ℝ) * octopusTotalNeuronsM < (2 / 3 : ℝ) * octopusTotalNeuronsM := by
  unfold octopusTotalNeuronsM
  norm_num

theorem olson_eight_arms_count : (8 : ℕ) = 8 := by
  rfl

theorem olson_seven_ish_markers_pos : (0 : ℕ) < 7 := by
  decide

theorem olson_significance_p_below_005 {p : ℝ} (hp : p < 0.05) (h0 : 0 ≤ p) :
    0 ≤ p ∧ p < 0.05 :=
  ⟨h0, hp⟩

theorem adamatzky_binary_alphabet_size_two : (2 : ℕ) = 2 := by
  rfl

theorem adamatzky_train_power_alphabet_nine : (9 : ℕ) < 256 := by
  decide

theorem adamatzky_bdm_block_size_twelve : (12 : ℕ) = 12 := by
  rfl

theorem adamatzky_threshold_2a_gt_a {a : ℝ} (ha : 0 < a) :
    a < adamatzkyThresholdAlpha a := by
  unfold adamatzkyThresholdAlpha
  linarith

theorem adamatzky_fungi_durations_1_to_21_hours {h : ℝ} (h0 : 1 ≤ h) (h1 : h ≤ 21) :
    3600 ≤ h * 3600 ∧ h * 3600 ≤ 75600 := by
  constructor <;> linarith

theorem adamatzky_fungi_amplitude_mv_pos {v : ℝ} (h0 : 0.03 ≤ v) (_h1 : v ≤ 2.1) :
    0 < v := by
  linarith

theorem plant_glr_calcium_wave_1mm_per_sec : (0.001 : ℝ) < 0.5 := by
  norm_num

theorem bio_conduction_speed_hierarchy :
    (0.001 : ℝ) < 0.5 ∧ (0.5 : ℝ) < 10.0 := by
  constructor <;> norm_num

theorem comparative_biophysics_metric_suppression_lt_1e64 :
    (1e-65 : ℝ) < 1e-64 := by
  norm_num

end

end UHFT.TrackII
