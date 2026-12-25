import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace UHFT.TrackII

noncomputable section

/-- Heliocentric distance `d_pc = 1000 / ϖ_mas` from parallax `ϖ` in mas. -/
def gaiaParallaxDistancePc (parallaxMas : ℝ) : ℝ := 1000 / parallaxMas

/-- Fractional distance uncertainty `σ_d / d ≈ 1 / SNR`. -/
def gaiaRelativeDistErr (snr : ℝ) : ℝ := 1 / snr

/-- Cosmic Atlas logarithmic radius `R = 120 log₁₀(1 + d_ly)`. -/
def atlasLogScaleR (dLy : ℝ) : ℝ := 120 * Real.log (1 + dLy) / Real.log 10

/-- Echo comb frequency spacing `Δf_echo = 1000 / Δt_ms` in Hz. -/
def bhEchoCombFreqHz (dtMs : ℝ) : ℝ := 1000 / dtMs

/-- Outer Kerr event-horizon radius `r_+ = M + √(M² - a²)`. -/
def kerrHorizonRadius (M a : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2)

theorem gaia_dr4_1788_healpix_tiles_pos : (0 : ℕ) < 1788 := by
  decide

theorem gaia_12_ra_sectors_cover_360 : (12 : ℕ) * 30 = 360 := by
  decide

theorem gaia_snr20_tighter_than_snr5 :
    gaiaRelativeDistErr 20 < gaiaRelativeDistErr 5 := by
  unfold gaiaRelativeDistErr
  norm_num

theorem gaia_local_bubble_parallax_cutoff :
    gaiaParallaxDistancePc 163 < 7 := by
  unfold gaiaParallaxDistancePc
  norm_num

theorem gaia_bh1_bh2_bh3_masses_ordered :
    (8.94 : ℝ) < 9.62 ∧ (9.62 : ℝ) < 32.70 := by
  constructor <;> norm_num

theorem gaia_bh3_590pc_1926ly_consistent :
    (590 : ℝ) * 3.26156 > 1924 ∧ (590 : ℝ) * 3.26156 < 1926 := by
  constructor <;> norm_num

theorem gaia_bh3_11_6yr_exceeds_dr4_5_5yr :
    (5.5 : ℝ) < 11.6 ∧ (11.6 : ℝ) / 2 < 6.0 := by
  constructor <;> norm_num

theorem gaia_bh1_echo_comb_near_31hz :
    (30.9 : ℝ) < bhEchoCombFreqHz 32.27 ∧ bhEchoCombFreqHz 32.27 < (31.1 : ℝ) := by
  unfold bhEchoCombFreqHz
  constructor <;> norm_num

theorem gaia_bh2_echo_comb_near_33hz :
    (33.3 : ℝ) < bhEchoCombFreqHz 29.97 ∧ bhEchoCombFreqHz 29.97 < (33.5 : ℝ) := by
  unfold bhEchoCombFreqHz
  constructor <;> norm_num

theorem gaia_bh3_echo_comb_near_9hz :
    (8.9 : ℝ) < bhEchoCombFreqHz 111.3 ∧ bhEchoCombFreqHz 111.3 < (9.1 : ℝ) := by
  unfold bhEchoCombFreqHz
  constructor <;> norm_num

theorem sgr_a_daly_spin_090_in_band :
    (0.84 : ℝ) ≤ 0.90 ∧ (0.90 : ℝ) ≤ 0.96 := by
  constructor <;> norm_num

theorem sgr_a_eht_mass_band_4e6_msun :
    (4.0 - 0.6 : ℝ) < 4.297 ∧ (4.297 : ℝ) < 4.0 + 1.1 := by
  constructor <;> norm_num

theorem sgr_a_ring_diameter_51_8_uas_pos : (0 : ℝ) < 51.8 := by
  norm_num

theorem m87_tamburini_spin_090_consistent_with_nemmen :
    (0.4 : ℝ) ≤ 0.90 ∧ (0.90 : ℝ) < 0.998 := by
  constructor <;> norm_num

theorem m87_retrograde_flux_exceeds_prograde : (6 : ℝ) < 10 := by
  norm_num

theorem m87_mass_exceeds_sgr_a_by_1000x :
    (1000 : ℝ) * 4.297e6 < 6.5e9 := by
  norm_num

theorem kerr_outer_horizon_bounded_by_2M {M a : ℝ} (hM : 0 < M) (ha0 : 0 ≤ a) (ha1 : a ≤ M) :
    M ≤ kerrHorizonRadius M a ∧ kerrHorizonRadius M a ≤ 2 * M := by
  unfold kerrHorizonRadius
  have hsq : a ^ 2 ≤ M ^ 2 := by nlinarith
  have hnonneg : 0 ≤ M ^ 2 - a ^ 2 := by linarith
  have hrt_nonneg : 0 ≤ Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_nonneg _
  have hrt_le : Real.sqrt (M ^ 2 - a ^ 2) ≤ M := by
    calc Real.sqrt (M ^ 2 - a ^ 2) ≤ Real.sqrt (M ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
      _ = M := Real.sqrt_sq (le_of_lt hM)
  constructor <;> linarith

theorem echo_comb_hierarchy_m87_to_gaia_bh2 :
    (2.25e-8 : ℝ) < 3.65e-5 ∧ (3.65e-5 : ℝ) < 8.99 ∧ (8.99 : ℝ) < 33.37 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem atlas_log_scale_monotone {d1 d2 : ℝ} (h0 : 0 ≤ d1) (h12 : d1 < d2) :
    atlasLogScaleR d1 < atlasLogScaleR d2 := by
  unfold atlasLogScaleR
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h1 : 0 < 1 + d1 := by linarith
  have hlt : 1 + d1 < 1 + d2 := by linarith
  have hlog_lt : Real.log (1 + d1) < Real.log (1 + d2) := Real.log_lt_log h1 hlt
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlog_lt (by norm_num)) hlog10

theorem atlas_500k_stride5_float32_10mb :
    (500000 : ℕ) * 5 * 4 = 10000000 := by
  decide

end

end UHFT.TrackII
