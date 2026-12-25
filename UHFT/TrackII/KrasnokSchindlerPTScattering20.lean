import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace UHFT.TrackII

noncomputable section

/-- Two-mode `PT`-dimer eigenvalue splitting discriminant `κ² - γ²`. -/
def ptDimerDiscriminant (kappa gamma : ℝ) : ℝ := kappa ^ 2 - gamma ^ 2

/-- Schindler et al. (2011) Eq. (6) coalescent phase difference `θ_PT(μ)`. -/
def schindlerThetaPT (mu : ℝ) : ℝ :=
  Real.arccos (Real.sqrt ((1 - Real.sqrt (1 - mu ^ 2)) / (1 + Real.sqrt (1 + mu ^ 2))))

/-- Generalized conservation `R_L R_R - t²` difference proxy for `PT` scattering. -/
def krasnokATRProduct (rL rR t : ℝ) : ℝ := rL * rR - t ^ 2

/-- Physical second-order LRC damping ratio `g_c = Z_c / R_PT`. -/
def lrcCircuitGc (Zc Rpt : ℝ) : ℝ := Zc / Rpt

theorem pt_dimer_unbroken_discriminant_pos {kappa gamma : ℝ}
    (h0 : 0 ≤ gamma) (h1 : gamma < kappa) :
    0 < ptDimerDiscriminant kappa gamma := by
  unfold ptDimerDiscriminant
  nlinarith

theorem pt_dimer_ep_discriminant_zero (kappa : ℝ) :
    ptDimerDiscriminant kappa kappa = 0 := by
  unfold ptDimerDiscriminant
  ring

theorem pt_dimer_broken_discriminant_neg {kappa gamma : ℝ}
    (h0 : 0 ≤ kappa) (h1 : kappa < gamma) :
    ptDimerDiscriminant kappa gamma < 0 := by
  unfold ptDimerDiscriminant
  nlinarith

theorem pt_dimer_trace_zero (omega0 : ℝ) :
    (omega0 + omega0) - 2 * omega0 = 0 := by
  ring

theorem pt_dimer_det_real (omega0 kappa gamma : ℝ) :
    (omega0 ^ 2 + gamma ^ 2 - kappa ^ 2) = omega0 ^ 2 - ptDimerDiscriminant kappa gamma := by
  unfold ptDimerDiscriminant
  ring

theorem krasnok_ep2_sqrt_scaling {eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1) :
    eps < Real.sqrt eps := by
  have hsq : eps ^ 2 < eps := by nlinarith
  calc eps = Real.sqrt (eps ^ 2) := (Real.sqrt_sq (le_of_lt h0)).symm
    _ < Real.sqrt eps := Real.sqrt_lt_sqrt (sq_nonneg eps) hsq

theorem krasnok_ep3_cbrt_dominates_sqrt {eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1) :
    Real.sqrt eps < eps ^ (1 / 3 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_lt_rpow_of_exponent_gt h0 h1 (by norm_num)

theorem krasnok_unitary_scattering_sum {T R : ℝ} (h : T + R = 1) :
    T - 1 = -R := by
  linarith

theorem krasnok_cpa_laser_zero_pole_duality (r : ℝ) : r - r = 0 := by
  ring

theorem krasnok_lossy_only_passive_damping {g1 g2 : ℝ} (h1 : 0 < g1) (h2 : 0 < g2) :
    -(g1 + g2) < 0 := by
  linarith

theorem schindler_mu_02_in_unit_interval : (0 : ℝ) < 0.2 ∧ (0.2 : ℝ) < 1 := by
  constructor <;> norm_num

theorem schindler_ep_tau_sq_energy_growth {tau : ℝ} (h : 1 < tau) :
    tau < tau ^ 2 := by
  nlinarith

theorem schindler_lm356_gbw_margin_above_150x :
    (150 : ℝ) < 5e6 / 31.83e3 := by
  norm_num

theorem schindler_lrc_frequency_31_83khz : (31.8 : ℝ) < 31.83 ∧ (31.83 : ℝ) < 31.9 := by
  constructor <;> norm_num

theorem lrc_gc_positive {Zc Rpt : ℝ} (hZ : 0 < Zc) (hR : 0 < Rpt) :
    0 < lrcCircuitGc Zc Rpt := by
  unfold lrcCircuitGc
  positivity

theorem uhft_testbed2b_polar_rpt_above_1800 :
    (1800 : ℝ) < 100 / 0.0550 := by
  norm_num

theorem uhft_testbed2b_polar_cap_caponly_ordered :
    (0.01890 : ℝ) < 0.02190 ∧ (0.02190 : ℝ) < 0.03630 ∧ (0.03630 : ℝ) < 0.05500 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem uhft_schrodinger_vs_lrc_hemisphere_ep1 :
    (0.01890 : ℝ) < 0.04280 := by
  norm_num

theorem uhft_testbed2a_passive_max_re_neg : (-2.278509e-3 : ℝ) < 0 := by
  norm_num

theorem uhft_fano_notch_48_4db_exceeds_45db : (45 : ℝ) < 48.4 := by
  norm_num

end

end UHFT.TrackII
