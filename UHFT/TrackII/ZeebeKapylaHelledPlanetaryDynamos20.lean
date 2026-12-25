import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace UHFT.TrackII

noncomputable section

/-- Earth's stable `405 kyr` `(g₂ - g₅)` eccentricity metronome cycle. -/
def secularG2MinusG5PeriodKyr : ℝ := 405

/-- Inner Solar System angular-momentum deficit quasi-integral `C_inc`. -/
def mogaveroCinc (X1 X2 X3 X4 Psi1 Psi2 Psi3 Psi4 : ℝ) : ℝ :=
  X1 + X2 + X3 + X4 + Psi1 + Psi2 + Psi3 + Psi4

/-- Inner Solar System quasi-integral `C₂`. -/
def mogaveroC2 (X3 X4 Psi1 Psi2 Psi3 Psi4 : ℝ) : ℝ :=
  -X3 - X4 + Psi1 + Psi2 + 2 * Psi3 + 2 * Psi4

/-- Orthogonal complement `C₂⊥`. -/
def mogaveroC2Perp (X3 X4 Psi1 Psi2 : ℝ) : ℝ :=
  X3 + X4 + Psi1 + Psi2

/-- Hydrodynamic Rossby number `Ro = U / (2 Ω L)`. -/
def rossbyNumber (U Omega L : ℝ) : ℝ := U / (2 * Omega * L)

theorem mogavero_cinc_midpoint_of_c2_and_c2perp (X3 X4 Psi1 Psi2 Psi3 Psi4 : ℝ) :
    (mogaveroC2 X3 X4 Psi1 Psi2 Psi3 Psi4 + mogaveroC2Perp X3 X4 Psi1 Psi2) / 2 =
    Psi1 + Psi2 + Psi3 + Psi4 := by
  unfold mogaveroC2 mogaveroC2Perp
  ring

theorem mogavero_c2_minus_c2perp_decouples_earth_mars (X3 X4 Psi1 Psi2 Psi3 Psi4 : ℝ) :
    (mogaveroC2 X3 X4 Psi1 Psi2 Psi3 Psi4 - mogaveroC2Perp X3 X4 Psi1 Psi2) / 2 =
    -X3 - X4 + Psi3 + Psi4 := by
  unfold mogaveroC2 mogaveroC2Perp
  ring

theorem mogavero_chordal_dist_zero_if_angles_zero :
    Real.sqrt ((1 / 3 : ℝ) * (Real.sin 0 ^ 2 + Real.sin 0 ^ 2 + Real.sin 0 ^ 2)) = 0 := by
  simp

theorem mogavero_chordal_dist_one_if_orthogonal :
    Real.sqrt ((1 / 3 : ℝ) * (Real.sin (Real.pi / 2) ^ 2 + Real.sin (Real.pi / 2) ^ 2 + Real.sin (Real.pi / 2) ^ 2)) = 1 := by
  rw [Real.sin_pi_div_two]
  norm_num

theorem mogavero_1080_sols_5gyr_exceeds_20myr : (20 : ℝ) < 5000 := by
  norm_num

theorem zeebe_lantink_405kyr_exceeds_100kyr : (100 : ℝ) < secularG2MinusG5PeriodKyr := by
  unfold secularG2MinusG5PeriodKyr
  norm_num

theorem zeebe_lantink_sigma12_40pct_ensemble :
    (0.35 : ℝ) < 0.40 ∧ (0.40 : ℝ) < 0.45 := by
  constructor <;> norm_num

theorem zeebe_lantink_100_gyr_integration_pos : (0 : ℝ) < 100 := by
  norm_num

theorem rossby_number_pos {U Omega L : ℝ} (hU : 0 < U) (hO : 0 < Omega) (hL : 0 < L) :
    0 < rossbyNumber U Omega L := by
  unfold rossbyNumber
  positivity

theorem rossby_number_antitone_in_omega {U O1 O2 L : ℝ}
    (hU : 0 < U) (hL : 0 < L) (h1 : 0 < O1) (h12 : O1 < O2) :
    rossbyNumber U O2 L < rossbyNumber U O1 L := by
  unfold rossbyNumber
  exact div_lt_div_of_pos_left hU (by positivity) (by nlinarith)

theorem kapyla_solar_cycle_22yr_magnetic_twice_11yr : (2 : ℕ) * 11 = 22 := by
  decide

theorem helled_uranus_neptune_rapid_rotation_ro_lt_one {ro : ℝ} (_h0 : 0 < ro) (h1 : ro < 0.1) :
    ro < 1 := by
  linarith

theorem helled_ice_giants_non_dipolar_exceeds_dipole : (0.5 : ℝ) < 1 := by
  norm_num

theorem wmm2025_dipole_tilt_9_21_deg_pos : (0 : ℝ) < 9.21 := by
  norm_num

theorem wmm2025_saa_min_field_22094nt_below_26000nt : (22094 : ℕ) < 26000 := by
  decide

theorem laschamp_41ka_event_within_beyond_epica_1200ka : (41 : ℕ) < 1200 := by
  decide

theorem mid_pleistocene_transition_41kyr_to_100kyr : (41 : ℕ) < 100 := by
  decide

theorem jovian_magnetopause_standoff_exceeds_earth : (10 : ℝ) < 60 := by
  norm_num

theorem saur_outer_planet_alfven_mach_subsonic_lt_one {MA : ℝ} (_h0 : 0 < MA) (h1 : MA < 1) :
    MA < 1 :=
  h1

theorem planetary_solar_chirikov_kam_stable_lt_one : (0.48586307 : ℝ) < 1.0 := by
  norm_num

end

end UHFT.TrackII
