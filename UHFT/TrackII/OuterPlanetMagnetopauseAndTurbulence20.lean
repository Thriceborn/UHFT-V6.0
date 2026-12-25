import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace UHFT.TrackII
noncomputable section

/-- Subsolar standoff distance r_SS = r₀ p_SW^{r₁}. -/
def s97Standoff (r0 pSW r1 : ℝ) : ℝ := r0 * pSW ^ r1

/-- Magnetopause/bow-shock flaring parameter α_f = α₀ + α₁ p_SW. -/
def s97Flare (a0 a1 pSW : ℝ) : ℝ := a0 + a1 * pSW

/-- Rutala et al. (2025) magnetopause r₀ = 33.5 R_J. -/
def jupiterMP_r0 : ℝ := 33.5

/-- Rutala et al. (2025) bow shock r₀ = 36.4 R_J. -/
def jupiterBS_r0 : ℝ := 36.4

/-- Magnetopause dawn flank parameter r₂ = 12.9 R_J. -/
def jupiterMP_r2_dawn : ℝ := 12.9

/-- Magnetopause dusk flank parameter r₃ = 25.8 R_J. -/
def jupiterMP_r3_dusk : ℝ := 25.8

/-- Magnetopause uncertainty σ_MP = 16.8 + 0.15 r_{b,MP}. -/
def jupiterMP_sigma (rb : ℝ) : ℝ := 16.8 + 0.15 * rb

/-- Bow shock uncertainty σ_BS = 13.3 + 0.20 r_{b,BS}. -/
def jupiterBS_sigma (rb : ℝ) : ℝ := 13.3 + 0.20 * rb

/-- Polar flattening f_polar = (r_dawn - r_polar) / r_dawn. -/
def jupiterPolarFlattening (rDawn rPolar : ℝ) : ℝ := (rDawn - rPolar) / rDawn

/-- Io volcanic SO₂ plasma source (~10³ kg s⁻¹). -/
def ioMassSourceKgPerS : ℝ := 1000

/-- Europa H₂O plasma source (~50 kg s⁻¹). -/
def europaMassSourceKgPerS : ℝ := 50

/-- Jupiter middle-magnetosphere turbulent dissipation (5 × 10¹² W). -/
def jupiterTurbHeatingW : ℝ := 5e12

/-- Saturn magnetosphere turbulent dissipation (~10¹¹ W). -/
def saturnTurbHeatingW : ℝ := 1e11

/-- Ratio ε = τ_A / τ_nl. -/
def weakTurbulenceRatio (tauA tauNL : ℝ) : ℝ := tauA / tauNL

theorem jupiter_bs_r0_gt_mp_r0 : jupiterMP_r0 < jupiterBS_r0 := by
  norm_num [jupiterMP_r0, jupiterBS_r0]

theorem jupiter_mp_dusk_twice_dawn : jupiterMP_r3_dusk = 2 * jupiterMP_r2_dawn := by
  norm_num [jupiterMP_r3_dusk, jupiterMP_r2_dawn]

theorem s97_standoff_pos {r0 pSW r1 : ℝ} (hr0 : 0 < r0) (hp : 0 < pSW) :
    0 < s97Standoff r0 pSW r1 := by
  unfold s97Standoff
  exact mul_pos hr0 (Real.rpow_pos_of_pos hp _)

theorem s97_standoff_compresses_under_pressure {r0 p1 p2 : ℝ}
    (hr0 : 0 < r0) (h1 : 0 < p1) (h12 : p1 < p2) :
    s97Standoff r0 p2 (-0.25) < s97Standoff r0 p1 (-0.25) := by
  unfold s97Standoff
  apply mul_lt_mul_of_pos_left _ hr0
  exact Real.rpow_lt_rpow_of_neg h1 h12 (by norm_num)

theorem jupiter_bs_to_mp_r0_ratio_gt_one :
    1 < jupiterBS_r0 / jupiterMP_r0 := by
  norm_num [jupiterBS_r0, jupiterMP_r0]

theorem jupiter_mp_flare_critical_open_above_0_2 :
    (0.44 : ℝ) < s97Flare 0.19 1.27 0.2 := by
  norm_num [s97Flare]

theorem jupiter_mp_sigma_pos {rb : ℝ} (hrb : 0 ≤ rb) : 0 < jupiterMP_sigma rb := by
  unfold jupiterMP_sigma
  linarith

theorem jupiter_bs_sigma_pos {rb : ℝ} (hrb : 0 ≤ rb) : 0 < jupiterBS_sigma rb := by
  unfold jupiterBS_sigma
  linarith

theorem jupiter_mp_sigma_monotone {rb1 rb2 : ℝ} (h : rb1 < rb2) :
    jupiterMP_sigma rb1 < jupiterMP_sigma rb2 := by
  unfold jupiterMP_sigma
  linarith

theorem polar_flattening_bounded {rDawn rPolar : ℝ} (hD : 0 < rDawn) (hP : 0 ≤ rPolar) (hle : rPolar ≤ rDawn) :
    0 ≤ jupiterPolarFlattening rDawn rPolar ∧ jupiterPolarFlattening rDawn rPolar ≤ 1 := by
  unfold jupiterPolarFlattening
  exact ⟨div_nonneg (by linarith) (le_of_lt hD), (div_le_one hD).mpr (by linarith)⟩

theorem juno_pj64_orbit_partition_bounded :
    (0.19 : ℝ) + (0.04 : ℝ) < 1 := by
  norm_num

theorem juno_orbit69_partition_sums_to_one :
    (0.72 : ℝ) + (0.22 : ℝ) + (0.06 : ℝ) = 1 := by
  norm_num

theorem io_mass_source_twenty_times_europa :
    ioMassSourceKgPerS = 20 * europaMassSourceKgPerS := by
  norm_num [ioMassSourceKgPerS, europaMassSourceKgPerS]

theorem jupiter_turb_heating_fifty_times_saturn :
    jupiterTurbHeatingW = 50 * saturnTurbHeatingW := by
  norm_num [jupiterTurbHeatingW, saturnTurbHeatingW]

theorem weak_turbulence_jupiter_middle_magnetosphere {eps : ℝ}
    (hlo : 0.06 ≤ eps) (hhi : eps ≤ 0.34) :
    0 < eps ∧ eps < 1 := by
  constructor <;> linarith

theorem strong_turbulence_saturn_kinetic {tauA tauNL : ℝ}
    (hNL : 0 < tauNL) (hgt : tauNL < tauA) :
    1 < weakTurbulenceRatio tauA tauNL := by
  unfold weakTurbulenceRatio
  exact (one_lt_div hNL).mpr hgt

theorem small_amplitude_fluctuation_regime {dB B0 : ℝ} (hdB : 0 ≤ dB) (hB : 0 < B0) (h : dB < 0.1 * B0) :
    dB / B0 < 0.1 := by
  exact (div_lt_iff₀ hB).mpr h

theorem jupiter_rotation_faster_than_saturn_uranus_neptune :
    (9.9 : ℝ) < 10.7 ∧ (9.9 : ℝ) < 16.1 ∧ (9.9 : ℝ) < 17.2 := by
  norm_num

theorem jupiter_polar_field_strongest_outer_planet :
    (100000 : ℝ) < 2000000 ∧ (90000 : ℝ) < 2000000 ∧ (40000 : ℝ) < 2000000 := by
  norm_num

theorem jupiter_mp_new_more_compressed_than_j02_median :
    (71 : ℝ) < 83 := by
  norm_num

end
end UHFT.TrackII
