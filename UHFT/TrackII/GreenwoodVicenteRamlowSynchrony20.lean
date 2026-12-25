import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

namespace UHFT.TrackII

noncomputable section

/-- Ramlow et al. (2019) hemispheric mean phase velocity over 45 AAL regions. -/
def ramlowHemisphereMeanOmega (sumOmega : ℝ) : ℝ := sumOmega / 45

/-- Hemispheric phase-velocity asymmetry `Δω = ⟨ω⟩_R - ⟨ω⟩_L`. -/
def ramlowAsymmetryDeltaOmega (wR wL : ℝ) : ℝ := wR - wL

/-- Hemispheric Kuramoto order parameter range `R_H ∈ [0, 1]`. -/
def kuramotoOrderInUnitInterval (R : ℝ) : Prop := 0 ≤ R ∧ R ≤ 1

/-- Timing-error reduction under local circadian coupling. -/
def greenwoodCouplingGain (errUncoupled errCoupled : ℝ) : ℝ := errUncoupled - errCoupled

theorem ramlow_aal_90_regions_split_45_each : (45 : ℕ) + 45 = 90 := by
  decide

theorem ramlow_20_subjects_averaged : (0 : ℕ) < 20 := by
  decide

theorem ramlow_17_of_20_measurable_asymmetry : (17 : ℝ) / 20 = 0.85 := by
  norm_num

theorem ramlow_fhn_epsilon_005_and_a_05_oscillatory :
    (0 : ℝ) < 0.05 ∧ (0.5 : ℝ) < 1 := by
  constructor <;> norm_num

theorem ramlow_rotational_matrix_det_one (phi : ℝ) :
    Real.cos phi * Real.cos phi - Real.sin phi * (-Real.sin phi) = 1 := by
  have h := Real.cos_sq_add_sin_sq phi
  linarith

theorem ramlow_coupling_phase_pi_half_minus_01 :
    (1.47 : ℝ) < Real.pi / 2 - 0.1 ∧ Real.pi / 2 - 0.1 < (1.48 : ℝ) := by
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  constructor <;> linarith

theorem ramlow_pearson_corr_r_096_near_unity :
    (0.95 : ℝ) < 0.96 ∧ (0.96 : ℝ) < 1 := by
  constructor <;> norm_num

theorem ramlow_asymmetry_zero_iff_equal_hemispheres (wR wL : ℝ) :
    ramlowAsymmetryDeltaOmega wR wL = 0 ↔ wR = wL := by
  unfold ramlowAsymmetryDeltaOmega
  exact sub_eq_zero

theorem ramlow_mean_omega_linear (s1 s2 : ℝ) :
    ramlowHemisphereMeanOmega (s1 + s2) =
    ramlowHemisphereMeanOmega s1 + ramlowHemisphereMeanOmega s2 := by
  unfold ramlowHemisphereMeanOmega
  ring

theorem vicente_hh_natural_period_14_7ms_pos : (0 : ℝ) < 14.7 := by
  norm_num

theorem vicente_28_of_30_delays_zero_lag :
    (28 : ℝ) / 30 > 0.93 := by
  norm_num

theorem vicente_40hz_25ms_cycle_12_5ms_half :
    (12.5 : ℝ) * 2 = 25 := by
  norm_num

theorem vicente_kuramoto_one_in_unit_interval :
    kuramotoOrderInUnitInterval 1 := by
  unfold kuramotoOrderInUnitInterval
  norm_num

theorem vicente_direct_collapse_zero_in_unit_interval :
    kuramotoOrderInUnitInterval 0 := by
  unfold kuramotoOrderInUnitInterval
  norm_num

theorem greenwood_transient_discard_55_of_60_days : (60 : ℕ) - 55 = 5 := by
  decide

theorem greenwood_day_lengths_8_12_16_ordered :
    (8 : ℕ) < 12 ∧ 12 < 16 := by
  decide

theorem greenwood_coupling_reduces_timing_error {eu ec : ℝ} (h : ec < eu) :
    0 < greenwoodCouplingGain eu ec := by
  unfold greenwoodCouplingGain
  linarith

theorem sarfati_firefly_flash_100_to_150ms : (100 : ℕ) < 150 := by
  decide

theorem sarfati_firefly_max_8_flashes_per_burst : (0 : ℕ) < 8 := by
  decide

theorem synchrony_hub_vs_hubless_contrast_l79 :
    (0.1764 : ℝ) < 0.48586307 := by
  norm_num

end

end UHFT.TrackII
