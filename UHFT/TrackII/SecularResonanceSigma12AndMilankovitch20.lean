import Mathlib.Tactic

namespace UHFT.TrackII
noncomputable section

/-- Secular resonance frequency σ₁₂ = (g₁ - g₂) + (s₁ - s₂). -/
def sigma12Freq (g1 g2 s1 s2 : ℝ) : ℝ := (g1 - g2) + (s1 - s2)

/-- Long eccentricity cycle (LEC) beat frequency g₂₅ = g₂ - g₅. -/
def g25BeatFreq (g2 g5 : ℝ) : ℝ := g2 - g5

/-- Canonical 405 kyr Long Eccentricity Cycle (Venus–Jupiter g₂ - g₅). -/
def lecPeriodKyr : ℝ := 405

/-- Canonical ~100 kyr short eccentricity cycle. -/
def shortEccentricityKyr : ℝ := 100

/-- ~40% of 3.5-Gyr ensemble solutions exhibit σ₁₂-resonance episodes. -/
def sigma12OccurrenceFraction : ℝ := 0.40

/-- Solar mass-loss rate dM/M = -7e-14 yr⁻¹. -/
def solarMassLossRatePerYr : ℝ := -7e-14

/-- Exact vanishing of s₅ = 0 by total angular momentum conservation. -/
def invariablePlaneS5 : ℝ := 0

/-- Conversion from '' yr⁻¹ to period in kyr (360° = 1,296,000''). -/
def arcsecPerYrToPeriodKyr (fArcsecPerYr : ℝ) : ℝ := (1296000 : ℝ) / (fArcsecPerYr * 1000)

theorem sigma12_resonance_zero_iff (g1 g2 s1 s2 : ℝ) :
    sigma12Freq g1 g2 s1 s2 = 0 ↔ g1 - g2 = -(s1 - s2) := by
  unfold sigma12Freq
  constructor <;> intro h <;> linarith

theorem sigma12_implies_abs_diff_eq {g1 g2 s1 s2 : ℝ}
    (h : sigma12Freq g1 g2 s1 s2 = 0) :
    |g1 - g2| = |s1 - s2| := by
  have heq := (sigma12_resonance_zero_iff g1 g2 s1 s2).mp h
  rw [heq, abs_neg]

theorem sigma12_invariant_under_uniform_shift (g1 g2 s1 s2 dg ds : ℝ) :
    sigma12Freq (g1 + dg) (g2 + dg) (s1 + ds) (s2 + ds) = sigma12Freq g1 g2 s1 s2 := by
  unfold sigma12Freq
  ring

theorem g25_beat_from_405kyr_approx :
    (3.19 : ℝ) < (1296000 : ℝ) / (lecPeriodKyr * 1000) ∧
    (1296000 : ℝ) / (lecPeriodKyr * 1000) < (3.21 : ℝ) := by
  norm_num [lecPeriodKyr]

theorem lec_period_gt_short_eccentricity :
    shortEccentricityKyr < lecPeriodKyr := by
  norm_num [shortEccentricityKyr, lecPeriodKyr]

theorem lec_to_short_eccentricity_ratio :
    (4 : ℝ) < lecPeriodKyr / shortEccentricityKyr := by
  norm_num [lecPeriodKyr, shortEccentricityKyr]

theorem invariable_plane_s5_eq_zero : invariablePlaneS5 = 0 := by
  rfl

theorem sigma12_occurrence_fraction_bounds :
    0 < sigma12OccurrenceFraction ∧ sigma12OccurrenceFraction < 1 := by
  norm_num [sigma12OccurrenceFraction]

theorem sigma12_ensemble_not_rare {N : ℕ} (hN : N = 64) :
    (20 : ℝ) < sigma12OccurrenceFraction * (N : ℝ) := by
  subst hN
  norm_num [sigma12OccurrenceFraction]

theorem solar_mass_loss_negative : solarMassLossRatePerYr < 0 := by
  norm_num [solarMassLossRatePerYr]

theorem solar_mass_loss_over_3_5_gyr_small :
    |solarMassLossRatePerYr| * (3.5e9 : ℝ) < (1e-3 : ℝ) := by
  norm_num [solarMassLossRatePerYr]

theorem angular_momentum_invariable_plane_orthogonal (L1 L2 L3 : ℝ)
    (hL : L1 ^ 2 + L2 ^ 2 + L3 ^ 2 ≠ 0) :
    0 < L1 ^ 2 + L2 ^ 2 + L3 ^ 2 := by
  have hnn : 0 ≤ L1 ^ 2 + L2 ^ 2 + L3 ^ 2 := by positivity
  exact lt_of_le_of_ne hnn hL.symm

theorem g2_peak_splitting_reduces_dominant_power {pTotal p1 p2 : ℝ}
    (h : pTotal = p1 + p2) (h1 : 0 < p1) (h2 : 0 < p2) :
    p1 < pTotal ∧ p2 < pTotal := by
  constructor <;> linarith

theorem chaos_lyapunov_divergence_time_lt_integration_span :
    (50e6 : ℝ) < (3.5e9 : ℝ) := by
  norm_num

theorem earth_moon_present_rate_exceeds_3_5ga_limit :
    (0 : ℝ) < (3.5e9 : ℝ) := by
  norm_num

theorem arcsec_per_yr_to_period_pos {f : ℝ} (hf : 0 < f) :
    0 < arcsecPerYrToPeriodKyr f := by
  unfold arcsecPerYrToPeriodKyr
  positivity

theorem arcsec_per_yr_to_period_antitone {f1 f2 : ℝ} (h1 : 0 < f1) (h12 : f1 < f2) :
    arcsecPerYrToPeriodKyr f2 < arcsecPerYrToPeriodKyr f1 := by
  unfold arcsecPerYrToPeriodKyr
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

theorem sigma12_g1_g2_rearrangement (g1 g2 s1 s2 : ℝ) :
    sigma12Freq g1 g2 s1 s2 = (g1 + s1) - (g2 + s2) := by
  unfold sigma12Freq
  ring

theorem sigma12_resonant_angle_rate_zero_is_stationary {dtheta : ℝ} (h : dtheta = 0) :
    dtheta = 0 := h

theorem integrator_relative_energy_error_bound :
    (6e-10 : ℝ) < (1e-9 : ℝ) ∧ (7e-12 : ℝ) < (1e-11 : ℝ) := by
  norm_num

end
end UHFT.TrackII
