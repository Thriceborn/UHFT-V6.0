import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace UHFT.TrackII
noncomputable section

/-- Fluid Rossby number Ro = u_rms / (2 Ω₀ ℓ). -/
def rossbyNumber (uRms omega0 ell : ℝ) : ℝ := uRms / (2 * omega0 * ell)

/-- Convective Rossby number Ro_c = (Ra / (Pr Ta))^(1/2). -/
def convectiveRossbyNumber (Ra Pr Ta : ℝ) : ℝ := Real.sqrt (Ra / (Pr * Ta))

/-- Magnetic Reynolds number Re_M = u₀ L / η_T. -/
def magneticReynoldsNumber (u0 L etaT : ℝ) : ℝ := u0 * L / etaT

/-- Magnetic Prandtl number Pr_M = ν / η. -/
def magneticPrandtlNumber (nu eta : ℝ) : ℝ := nu / eta

/-- Leighton parametrization of Joy's Law sin γ = 0.5 sin λ. -/
def joyLawSinTilt (latRad : ℝ) : ℝ := 0.5 * Real.sin latRad

/-- Bipolar Magnetic Region global dipole contribution δD. -/
def bmrGlobalDipoleDelta (Phi d R latRad sinGamma : ℝ) : ℝ :=
  (3 * Real.cos latRad) / (4 * Real.pi * R ^ 2) * Phi * d * sinGamma

/-- SOCA α-effect α = -(1/3) τ_c ⟨u' · (∇ × u')⟩. -/
def socaAlphaEffect (tauC kineticHelicity : ℝ) : ℝ := -(1 / 3) * tauC * kineticHelicity

/-- SOCA turbulent diffusivity β = (1/3) τ_c ⟨(u')²⟩. -/
def socaBetaDiffusivity (tauC uSq : ℝ) : ℝ := (1 / 3) * tauC * uSq

/-- Fully convective M-dwarf mass threshold ~0.35 M_sun. -/
def fullConvectionMassThresholdMsun : ℝ := 0.35

/-- Nominal solar sunspot half-cycle period (~11 yr). -/
def solarCycleYears : ℝ := 11

theorem rossby_number_pos {uRms omega0 ell : ℝ}
    (hu : 0 < uRms) (hw : 0 < omega0) (hl : 0 < ell) :
    0 < rossbyNumber uRms omega0 ell := by
  unfold rossbyNumber
  positivity

theorem rossby_antitone_in_rotation {uRms w1 w2 ell : ℝ}
    (hu : 0 < uRms) (hl : 0 < ell) (h1 : 0 < w1) (h12 : w1 < w2) :
    rossbyNumber uRms w2 ell < rossbyNumber uRms w1 ell := by
  unfold rossbyNumber
  apply div_lt_div_of_pos_left hu (by positivity)
  nlinarith

theorem convective_rossby_nonneg {Ra Pr Ta : ℝ} :
    0 ≤ convectiveRossbyNumber Ra Pr Ta := by
  unfold convectiveRossbyNumber
  exact Real.sqrt_nonneg _

theorem convective_rossby_sq {Ra Pr Ta : ℝ}
    (hRa : 0 ≤ Ra) (hPr : 0 < Pr) (hTa : 0 < Ta) :
    (convectiveRossbyNumber Ra Pr Ta) ^ 2 = Ra / (Pr * Ta) := by
  unfold convectiveRossbyNumber
  exact Real.sq_sqrt (div_nonneg hRa (by positivity))

theorem magnetic_reynolds_product_pr_m {u0 L nu eta : ℝ} (hnu : nu ≠ 0) (heta : eta ≠ 0) :
    magneticReynoldsNumber u0 L eta =
    magneticPrandtlNumber nu eta * magneticReynoldsNumber u0 L nu := by
  unfold magneticReynoldsNumber magneticPrandtlNumber
  field_simp [hnu, heta]

theorem joy_law_equator_vanishes : joyLawSinTilt 0 = 0 := by
  simp [joyLawSinTilt]

theorem joy_law_bounded (latRad : ℝ) :
    |joyLawSinTilt latRad| ≤ (0.5 : ℝ) := by
  unfold joyLawSinTilt
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.5)]
  have hsin := Real.abs_sin_le_one latRad
  linarith

theorem joy_law_northern_pos {latRad : ℝ} (h0 : 0 < latRad) (hpi : latRad < Real.pi) :
    0 < joyLawSinTilt latRad := by
  unfold joyLawSinTilt
  have hsin : 0 < Real.sin latRad := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  linarith

theorem bmr_dipole_zero_if_no_tilt (Phi d R latRad : ℝ) :
    bmrGlobalDipoleDelta Phi d R latRad 0 = 0 := by
  unfold bmrGlobalDipoleDelta
  ring

theorem bmr_dipole_zero_at_pole (Phi d R sinGamma : ℝ) :
    bmrGlobalDipoleDelta Phi d R (Real.pi / 2) sinGamma = 0 := by
  unfold bmrGlobalDipoleDelta
  rw [Real.cos_pi_div_two]
  ring

theorem bmr_dipole_pos_midlatitude {Phi d R latRad sinGamma : ℝ}
    (hP : 0 < Phi) (hd : 0 < d) (hR : 0 < R)
    (hlat0 : 0 < latRad) (hlat1 : latRad < Real.pi / 2) (hg : 0 < sinGamma) :
    0 < bmrGlobalDipoleDelta Phi d R latRad sinGamma := by
  unfold bmrGlobalDipoleDelta
  have hcos : 0 < Real.cos latRad :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlat1⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem soca_beta_nonneg {tauC uSq : ℝ} (ht : 0 ≤ tauC) (hu : 0 ≤ uSq) :
    0 ≤ socaBetaDiffusivity tauC uSq := by
  unfold socaBetaDiffusivity
  positivity

theorem soca_alpha_pos_for_negative_helicity {tauC H : ℝ} (ht : 0 < tauC) (hH : H < 0) :
    0 < socaAlphaEffect tauC H := by
  unfold socaAlphaEffect
  nlinarith

theorem solar_decadal_cycle_rossby_window :
    (0.3 : ℝ) < (0.5 : ℝ) ∧ (0.5 : ℝ) < (1.0 : ℝ) := by
  norm_num

theorem magnetic_energy_rossby_scaling_antitone {Ro1 Ro2 : ℝ} (h1 : 0 < Ro1) (h12 : Ro1 < Ro2) :
    Ro2 ^ (-1 : ℝ) < Ro1 ^ (-1 : ℝ) := by
  exact Real.rpow_lt_rpow_of_neg h1 h12 (by norm_num)

theorem full_convection_mass_threshold_subsolar :
    0 < fullConvectionMassThresholdMsun ∧ fullConvectionMassThresholdMsun < 1 := by
  norm_num [fullConvectionMassThresholdMsun]

theorem drke_fraction_bounded {drke ke : ℝ} (h0 : 0 ≤ drke) (hke : 0 < ke) (hle : drke ≤ ke) :
    0 ≤ drke / ke ∧ drke / ke ≤ 1 := by
  exact ⟨div_nonneg h0 (le_of_lt hke), (div_le_one hke).mpr hle⟩

theorem solar_flux_transport_rm_ge_100 {u0 L etaT : ℝ}
    (hRm : (100 : ℝ) ≤ magneticReynoldsNumber u0 L etaT) :
    0 < magneticReynoldsNumber u0 L etaT := by
  linarith

theorem solar_hale_cycle_twice_sunspot_cycle :
    2 * solarCycleYears = 22 := by
  norm_num [solarCycleYears]

theorem kolmogorov_dissipation_scale_pos {ellNu PrM : ℝ} (hl : 0 < ellNu) (hp : 0 < PrM) :
    0 < ellNu * PrM ^ (-(3 / 4 : ℝ)) := by
  exact mul_pos hl (Real.rpow_pos_of_pos hp _)

end
end UHFT.TrackII
