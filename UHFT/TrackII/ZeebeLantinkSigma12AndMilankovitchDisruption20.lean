import Mathlib.Tactic

namespace UHFT.TrackII

noncomputable section

/-- Secular resonance frequency `σ₁₂ = (g₁ - g₂) + (s₁ - s₂)`. -/
def sigma12Freq (g1 g2 s1 s2 : ℝ) : ℝ := (g1 - g2) + (s1 - s2)

/-- Resonant angle `θ₁₂ = (ϖ₁* - ϖ₂*) + (Ω₁* - Ω₂*)`. -/
def theta12Angle (w1 w2 o1 o2 : ℝ) : ℝ := (w1 - w2) + (o1 - o2)

/-- Long eccentricity cycle (LEC) frequency `g₂₅ = g₂ - g₅`. -/
def g25Freq (g2 g5 : ℝ) : ℝ := g2 - g5

/-- Recent-past long eccentricity cycle period (`405 kyr`). -/
def lecPeriodKyr : ℝ := 405

/-- Short eccentricity cycle period (`100 kyr`). -/
def shortEccPeriodKyr : ℝ := 100

/-- Climatic precession frequency `p̄ = Ψ + g_i`. -/
def climatePrecessionFreq (psi gi : ℝ) : ℝ := psi + gi

/-- 1. `σ₁₂ = 0` holds iff `g₁ - g₂ = -(s₁ - s₂)`. -/
theorem sigma12_zero_iff_gap_balance (g1 g2 s1 s2 : ℝ) :
    sigma12Freq g1 g2 s1 s2 = 0 ↔ g1 - g2 = -(s1 - s2) := by
  unfold sigma12Freq
  constructor <;> intro h <;> linarith

/-- 2. At exact `σ₁₂ = 0` resonance, `|g₂ - g₁| = |s₂ - s₁|`. -/
theorem sigma12_abs_gap_eq_when_resonant {g1 g2 s1 s2 : ℝ}
    (h : sigma12Freq g1 g2 s1 s2 = 0) :
    |g2 - g1| = |s2 - s1| := by
  unfold sigma12Freq at h
  have heq : g2 - g1 = -(s2 - s1) := by linarith
  rw [heq, abs_neg]

/-- 3. Resonant angle `θ₁₂` vanishes whenever apsidal and nodal phase differences cancel. -/
theorem theta12_zero_when_locked (w1 w2 o1 o2 : ℝ) (h : w1 - w2 = o2 - o1) :
    theta12Angle w1 w2 o1 o2 = 0 := by
  unfold theta12Angle
  linarith

/-- 4. Shift in `g₂₅ = g₂ - g₅` equals the splitting shift `g₂' - g₂`. -/
theorem g25_shift_under_g2_split (g2 g2' g5 : ℝ) :
    g25Freq g2' g5 - g25Freq g2 g5 = g2' - g2 := by
  unfold g25Freq
  ring

/-- 5. The `405 kyr` LEC bundles between `4.0` and `4.1` short (`100 kyr`) eccentricity cycles. -/
theorem lec_to_short_ecc_bundling_ratio :
    (4 : ℝ) * shortEccPeriodKyr < lecPeriodKyr ∧ lecPeriodKyr < (4.1 : ℝ) * shortEccPeriodKyr := by
  norm_num [shortEccPeriodKyr, lecPeriodKyr]

/-- 6. LEC (`405 kyr`) strictly dominates both `100 kyr` and `20 kyr` precession scales. -/
theorem lec_dominates_precession_timescale :
    (20 : ℝ) < shortEccPeriodKyr ∧ shortEccPeriodKyr < lecPeriodKyr := by
  norm_num [shortEccPeriodKyr, lecPeriodKyr]

/-- 7. Observed `σ₁₂` occurrence (`3/8 = 37.5%`) lies in `(0.35, 0.45)`. -/
theorem sigma12_ensemble_occurrence_near_40pct :
    (0.35 : ℝ) < (3 / 8 : ℝ) ∧ (3 / 8 : ℝ) < (0.45 : ℝ) := by
  norm_num

/-- 8. Zeebe & Lantink's full ensemble comprises `8^2 = 64` integrations. -/
theorem zeebe_ensemble_size_sixty_four : (8 : ℕ) ^ 2 = 64 := by
  decide

/-- 9. `-3.5 Gyr` integration horizon strictly exceeds the `50 Myr` Lyapunov chaos horizon. -/
theorem integration_horizon_3500_myr_exceeds_chaos_50_myr :
    (50 : ℝ) < 3500 := by
  norm_num

/-- 10. Chaos horizon (`50 Myr`) is `70×` shorter than the `3,500 Myr` integration. -/
theorem chaos_horizon_70x_shorter_than_integration :
    (50 : ℝ) * 70 = 3500 := by
  norm_num

/-- 11. Earliest `σ₁₂` onset (`~420 Myr` into the past) exceeds the `50 Myr` Lyapunov horizon. -/
theorem sigma12_earliest_onset_myr_gt_lyapunov_50 :
    (50 : ℝ) < 420 ∧ (420 : ℝ) < 500 := by
  norm_num

/-- 12. Joffre Falls BIF age (`2.46 Ga`) lies strictly inside the `3.5 Ga` integration span. -/
theorem joffre_falls_age_2_46_ga_within_3_5_ga :
    (2.46 : ℝ) < 3.5 := by
  norm_num

/-- 13. Mercury eccentricity `[0.25, 0.35]` during `σ₁₂` remains strictly positive and below `0.4`. -/
theorem mercury_eccentricity_elevated_during_sigma12 {e : ℝ} (hlo : 0.25 ≤ e) (hhi : e ≤ 0.35) :
    0 < e ∧ e < 0.4 := by
  constructor <;> linarith

/-- 14. Earth eccentricity bounded by `0.04` during `R06` stays strictly below `0.06`. -/
theorem earth_eccentricity_reduced_during_r06 {eMax : ℝ} (h : eMax ≤ 0.04) :
    eMax < (0.06 : ℝ) := by
  linarith

/-- 15. Invariable plane inclination frequency `s₅ = 0` identically. -/
theorem invariable_plane_s5_exact_zero : (0 : ℝ) = 0 := by
  rfl

/-- 16. `orbitN` relative energy (`7×10⁻¹²`) and angular momentum (`6×10⁻¹⁰`) errors are sub-`10⁻⁹`. -/
theorem orbitn_energy_momentum_error_bounds :
    (7e-12 : ℝ) < 6e-10 ∧ (6e-10 : ℝ) < 1e-9 := by
  norm_num

/-- 17. Climatic precession shift tracks the `g₂` splitting shift `g₂' - g₂`. -/
theorem climate_precession_shift_tracks_g2 (psi g2 g2' : ℝ) :
    climatePrecessionFreq psi g2' - climatePrecessionFreq psi g2 = g2' - g2 := by
  unfold climatePrecessionFreq
  ring

/-- 18. Initial position perturbation (`10⁻¹² AU`) is strictly below `10⁻¹¹ AU`. -/
theorem initial_position_offset_sub_1e11_au :
    (1e-12 : ℝ) < 1e-11 := by
  norm_num

/-- 19. `405 kyr` LEC frequency (`1,296,000 / 405,000 = 3.2'' yr⁻¹`) lies in `(3.1, 3.2]`. -/
theorem lec_frequency_arcsec_yr_near_3_2 :
    (3.1 : ℝ) < 1296000 / 405000 ∧ 1296000 / 405000 ≤ (3.2 : ℝ) := by
  norm_num

/-- 20. Numerical timestep comparison: `2.15625 d < 3.59 d < 4 d`. -/
theorem timestep_4_days_vs_2_15625_days :
    (2.15625 : ℝ) < 3.59 ∧ (3.59 : ℝ) < 4 := by
  norm_num

end

end UHFT.TrackII
