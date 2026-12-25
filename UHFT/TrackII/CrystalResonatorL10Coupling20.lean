import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace UHFT.TrackII
noncomputable section

/-- Nominal room-temperature acoustic quality factor Q of high-purity α-quartz. -/
def qSiO2 : ℝ := 59000

/-- Nominal acoustic quality factor Q of silicon carbide (SiC) bulk resonators. -/
def qSiC : ℝ := 150000

/-- Nominal cryogenic acoustic quality factor Q of sapphire (Al₂O₃). -/
def qSapphire : ℝ := 1000000

/-- L₁₀ observer breathing-mode frequency f_O = 50.33 MHz under uniform star-hub coupling. -/
def fL10ObserverMHz : ℝ := 50.33

/-- L₁₀ apex mode frequency f_A = 62.69 MHz. -/
def fL10ApexMHz : ℝ := 62.69

/-- C₂₆(D₃h) passive PT-symmetric VNA center frequency f₀ = 15.9155 MHz. -/
def fC26PTMHz : ℝ := 15.9155

/-- 52:15 toroidal audio/ELF reference frequency. -/
def f05215Hz : ℝ := 1591.55

/-- Resonator -3 dB linewidth Δf = f₀ / Q. -/
def acousticBandwidthHz (f0 Q : ℝ) : ℝ := f0 / Q

/-- Electromechanical coupling factor k² = e² / (c ε). -/
def piezoelectricCouplingSq (e2 c eps : ℝ) : ℝ := e2 / (c * eps)

/-- Exact A₁-sector observer breathing eigenvalue λ_O = 10 w. -/
def l10ObserverEigenvalue (w : ℝ) : ℝ := 10 * w

/-- Exact A₁-sector apex eigenvalue λ_A = 9 w_s + w. -/
def l10ApexEigenvalue (ws w : ℝ) : ℝ := 9 * ws + w

theorem quartz_q_positive : 0 < qSiO2 := by
  norm_num [qSiO2]

theorem sic_exceeds_quartz_q : qSiO2 < qSiC := by
  norm_num [qSiO2, qSiC]

theorem sapphire_exceeds_sic_q : qSiC < qSapphire := by
  norm_num [qSiC, qSapphire]

theorem bandwidth_inverse_to_q {f0 Q1 Q2 : ℝ} (hf : 0 < f0) (h1 : 0 < Q1) (h12 : Q1 < Q2) :
    acousticBandwidthHz f0 Q2 < acousticBandwidthHz f0 Q1 := by
  unfold acousticBandwidthHz
  exact div_lt_div_of_pos_left hf h1 h12

theorem quartz_bandwidth_at_50MHz_upper :
    acousticBandwidthHz (50.33e6) qSiO2 < 860 := by
  norm_num [acousticBandwidthHz, qSiO2]

theorem sic_bandwidth_at_50MHz_upper :
    acousticBandwidthHz (50.33e6) qSiC < 340 := by
  norm_num [acousticBandwidthHz, qSiC]

theorem sapphire_bandwidth_at_50MHz_upper :
    acousticBandwidthHz (50.33e6) qSapphire < 51 := by
  norm_num [acousticBandwidthHz, qSapphire]

theorem l10_observer_lt_apex_freq : fL10ObserverMHz < fL10ApexMHz := by
  norm_num [fL10ObserverMHz, fL10ApexMHz]

theorem l10_freq_ratio_bounded :
    (1.24 : ℝ) < fL10ApexMHz / fL10ObserverMHz ∧ fL10ApexMHz / fL10ObserverMHz < (1.25 : ℝ) := by
  norm_num [fL10ApexMHz, fL10ObserverMHz]

theorem l10_observer_eigenvalue_pos {w : ℝ} (hw : 0 < w) : 0 < l10ObserverEigenvalue w := by
  unfold l10ObserverEigenvalue
  linarith

theorem l10_observer_apex_splitting (ws w : ℝ) :
    l10ApexEigenvalue ws w - l10ObserverEigenvalue w = 9 * (ws - w) := by
  unfold l10ApexEigenvalue l10ObserverEigenvalue
  ring

theorem l10_uniform_coupling_degeneracy (w : ℝ) :
    l10ApexEigenvalue w w = l10ObserverEigenvalue w := by
  unfold l10ApexEigenvalue l10ObserverEigenvalue
  ring

theorem l10_decoupled_above_when_ws_gt_w {ws w : ℝ} (h : w < ws) :
    l10ObserverEigenvalue w < l10ApexEigenvalue ws w := by
  unfold l10ObserverEigenvalue l10ApexEigenvalue
  linarith

theorem c26_pt_freq_lt_l10_observer : fC26PTMHz < fL10ObserverMHz := by
  norm_num [fC26PTMHz, fL10ObserverMHz]

theorem piezoelectric_coupling_pos {e2 c eps : ℝ} (he : 0 < e2) (hc : 0 < c) (heps : 0 < eps) :
    0 < piezoelectricCouplingSq e2 c eps := by
  unfold piezoelectricCouplingSq
  positivity

theorem piezoelectric_coupling_monotone_e2 {e1 e2 c eps : ℝ} (h12 : e1 < e2) (hc : 0 < c) (heps : 0 < eps) :
    piezoelectricCouplingSq e1 c eps < piezoelectricCouplingSq e2 c eps := by
  unfold piezoelectricCouplingSq
  exact div_lt_div_of_pos_right h12 (mul_pos hc heps)

theorem acoustic_q_energy_decay_positive {f0 Q t : ℝ} (hf : 0 < f0) (hQ : 0 < Q) (ht : 0 < t) :
    0 < Real.exp (-2 * Real.pi * f0 * t / Q) := by
  exact Real.exp_pos _

theorem acoustic_ringdown_monotone_in_q {f0 Q1 Q2 t : ℝ} (hf : 0 < f0) (h1 : 0 < Q1) (h12 : Q1 < Q2) (ht : 0 < t) :
    Real.exp (-2 * Real.pi * f0 * t / Q1) < Real.exp (-2 * Real.pi * f0 * t / Q2) := by
  apply Real.exp_lt_exp.mpr
  have hnum : 0 < 2 * Real.pi * f0 * t := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hdiv : (2 * Real.pi * f0 * t) / Q2 < (2 * Real.pi * f0 * t) / Q1 :=
    div_lt_div_of_pos_left hnum h1 h12
  rw [neg_div, neg_div]
  linarith

theorem l10_observer_to_c26_ratio_gt_three :
    (3 : ℝ) < fL10ObserverMHz / fC26PTMHz := by
  norm_num [fL10ObserverMHz, fC26PTMHz]

theorem crystal_resonator_classical_regime_bound {F Mstar : ℝ} (hF : 0 ≤ F) (hM : 0 < Mstar)
    (hsupp : F / (Mstar ^ 2) < (1e-32 : ℝ)) :
    (F / (Mstar ^ 2)) ^ 2 < (1e-64 : ℝ) := by
  have hnn : 0 ≤ F / (Mstar ^ 2) := div_nonneg hF (sq_nonneg Mstar)
  have hsq : (F / (Mstar ^ 2)) ^ 2 < (1e-32 : ℝ) ^ 2 := by nlinarith
  linarith [show (1e-32 : ℝ) ^ 2 = (1e-64 : ℝ) by norm_num]

end
end UHFT.TrackII
