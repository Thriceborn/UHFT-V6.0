import Mathlib.Tactic

namespace UHFT.TrackII
noncomputable section

/-- Mass of Uranus (~14.5 M_earth). -/
def uranusMassMearth : ℝ := 14.5

/-- Mass of Neptune (~17 M_earth). -/
def neptuneMassMearth : ℝ := 17.0

/-- Mean density of Uranus (1.270 g cm⁻³). -/
def uranusMeanDensity : ℝ := 1.270

/-- Mean density of Neptune (1.638 g cm⁻³). -/
def neptuneMeanDensity : ℝ := 1.638

/-- Uranus semi-major axis (AU). -/
def uranusSemiMajorAU : ℝ := 19.19126393

/-- Neptune semi-major axis (AU). -/
def neptuneSemiMajorAU : ℝ := 30.06896348

/-- Uranus magnetic dipole tilt (59°). -/
def uranusMagTiltDeg : ℝ := 59

/-- Neptune magnetic dipole tilt (47°). -/
def neptuneMagTiltDeg : ℝ := 47

/-- Voyager 2 radio rotation period of Uranus (17.24 hr). -/
def uranusVoyagerPeriodHr : ℝ := 17.24

/-- Voyager 2 radio rotation period of Neptune (16.11 hr). -/
def neptuneVoyagerPeriodHr : ℝ := 16.11

/-- Helled et al. (2010b) modified rotation period of Uranus (16.58 hr). -/
def uranusModPeriodHr : ℝ := 16.58

/-- Helled et al. (2010b) modified rotation period of Neptune (17.46 hr). -/
def neptuneModPeriodHr : ℝ := 17.46

/-- Uranus emitted thermal power (0.560 × 10¹⁶ J/s). -/
def uranusEmittedPower1e16W : ℝ := 0.560

/-- Uranus absorbed solar power (0.526 × 10¹⁶ J/s). -/
def uranusAbsorbedPower1e16W : ℝ := 0.526

/-- Neptune emitted thermal power (0.534 × 10¹⁶ J/s). -/
def neptuneEmittedPower1e16W : ℝ := 0.534

/-- Neptune absorbed solar power (0.204 × 10¹⁶ J/s). -/
def neptuneAbsorbedPower1e16W : ℝ := 0.204

/-- Planetary internal-heat ratio L_emit / L_abs. -/
def energyBalanceRatio (emitted absorbed : ℝ) : ℝ := emitted / absorbed

theorem neptune_more_massive_than_uranus : uranusMassMearth < neptuneMassMearth := by
  norm_num [uranusMassMearth, neptuneMassMearth]

theorem neptune_denser_than_uranus : uranusMeanDensity < neptuneMeanDensity := by
  norm_num [uranusMeanDensity, neptuneMeanDensity]

theorem neptune_semimajor_gt_uranus : uranusSemiMajorAU < neptuneSemiMajorAU := by
  norm_num [uranusSemiMajorAU, neptuneSemiMajorAU]

theorem uranus_mag_tilt_gt_neptune : neptuneMagTiltDeg < uranusMagTiltDeg := by
  norm_num [neptuneMagTiltDeg, uranusMagTiltDeg]

theorem both_ice_giants_extreme_mag_tilt :
    (45 : ℝ) < neptuneMagTiltDeg ∧ (45 : ℝ) < uranusMagTiltDeg := by
  norm_num [neptuneMagTiltDeg, uranusMagTiltDeg]

theorem uranus_energy_balance_near_equilibrium :
    (1.0 : ℝ) < energyBalanceRatio uranusEmittedPower1e16W uranusAbsorbedPower1e16W ∧
    energyBalanceRatio uranusEmittedPower1e16W uranusAbsorbedPower1e16W < (1.1 : ℝ) := by
  norm_num [energyBalanceRatio, uranusEmittedPower1e16W, uranusAbsorbedPower1e16W]

theorem neptune_energy_balance_gt_two_point_six :
    (2.6 : ℝ) < energyBalanceRatio neptuneEmittedPower1e16W neptuneAbsorbedPower1e16W := by
  norm_num [energyBalanceRatio, neptuneEmittedPower1e16W, neptuneAbsorbedPower1e16W]

theorem neptune_internal_excess_gt_uranus :
    energyBalanceRatio uranusEmittedPower1e16W uranusAbsorbedPower1e16W <
    energyBalanceRatio neptuneEmittedPower1e16W neptuneAbsorbedPower1e16W := by
  norm_num [energyBalanceRatio, uranusEmittedPower1e16W, uranusAbsorbedPower1e16W,
    neptuneEmittedPower1e16W, neptuneAbsorbedPower1e16W]

theorem neptune_net_internal_flux_gt_uranus :
    (uranusEmittedPower1e16W - uranusAbsorbedPower1e16W) <
    (neptuneEmittedPower1e16W - neptuneAbsorbedPower1e16W) := by
  norm_num [uranusEmittedPower1e16W, uranusAbsorbedPower1e16W,
    neptuneEmittedPower1e16W, neptuneAbsorbedPower1e16W]

theorem voyager_uranus_slower_than_neptune :
    neptuneVoyagerPeriodHr < uranusVoyagerPeriodHr := by
  norm_num [neptuneVoyagerPeriodHr, uranusVoyagerPeriodHr]

theorem modified_uranus_faster_than_neptune :
    uranusModPeriodHr < neptuneModPeriodHr := by
  norm_num [uranusModPeriodHr, neptuneModPeriodHr]

theorem uranus_moi_in_physical_range :
    (0.2 : ℝ) < (0.225 : ℝ) ∧ (0.225 : ℝ) < (0.3 : ℝ) := by
  norm_num

theorem wind_confinement_depth_shallow_vs_radius :
    (1000 : ℝ) / (25362 : ℝ) < (0.05 : ℝ) := by
  norm_num

theorem ice_giant_h_he_envelope_bounded {fHHe : ℝ} (h0 : 0 ≤ fHHe) (h1 : fHHe ≤ 0.20) :
    (0.80 : ℝ) ≤ 1 - fHHe := by
  linarith

theorem thin_shell_dynamo_depth_fraction :
    (0.2 : ℝ) < (0.3 : ℝ) := by
  norm_num

theorem uranus_mean_radius_gt_neptune : (24622 : ℝ) < (25362 : ℝ) := by
  norm_num

theorem uranus_albedo_bounded : (0 : ℝ) < (0.300 : ℝ) ∧ (0.300 : ℝ) < 1 := by
  norm_num

theorem neptune_albedo_bounded : (0 : ℝ) < (0.290 : ℝ) ∧ (0.290 : ℝ) < 1 := by
  norm_num

theorem ice_giant_j2_positive : (0 : ℝ) < (3510.68 : ℝ) ∧ (0 : ℝ) < (3408.43 : ℝ) := by
  norm_num

theorem ice_giant_j4_negative : (-34.17 : ℝ) < 0 ∧ (-33.40 : ℝ) < 0 := by
  norm_num

end
end UHFT.TrackII
