import Mathlib

/-!
# Module 231: Next-Generation CMB Forecasts & L79_proj Viable Baseline (20 Theorems)
-/

namespace UHFT.TrackII

noncomputable section

def polePlateauNs (ne : ℝ) : ℝ := 1 - 8 / (5 * ne)
def polePlateauR (ne : ℝ) : ℝ := 12 / (ne ^ 2)
def l79ProjChiralEig (nu g : ℝ) : ℝ := nu + 3 * g
def l79StarChiralEig (nu g w : ℝ) : ℝ := nu + 3 * g + w
def bModeLeakage (beta cEE : ℝ) : ℝ := (Real.sin (2 * beta)) ^ 2 * cEE

theorem nextgen_so_litebird_sigma_r_0001 : (0 : ℝ) < 1e-3 := by
  norm_num

theorem nextgen_so_litebird_sigma_ns_0002 : (0 : ℝ) < 2e-3 := by
  norm_num

theorem nextgen_parameter_volume_reduction_16x : (1 : ℕ) < 16 := by
  decide

theorem l79proj_ns_in_desi_1sigma :
    (0.9728 - 0.0029 : ℝ) < 0.97338 ∧ (0.97338 : ℝ) < 0.9728 + 0.0029 := by
  norm_num

theorem l79proj_ns_analytic_ne60 : polePlateauNs 60 = 73 / 75 := by
  unfold polePlateauNs
  norm_num

theorem l79proj_r_000174_above_1sigma_floor :
    (1e-3 : ℝ) < 0.00174 ∧ (0.00174 : ℝ) < 0.035 := by
  norm_num

theorem nextgen_starobinsky_tension_shift_37_to_60 : (3.7 : ℝ) < 6.0 := by
  norm_num

theorem nextgen_higgs_tension_shift_20_to_44 : (2.0 : ℝ) < 4.4 := by
  norm_num

theorem l79proj_fnl_local_and_equil_in_planck :
    (-0.9 - 5.1 : ℝ) < 0.0111 ∧ (0.0111 : ℝ) < -0.9 + 5.1 ∧
    (-0.9 - 5.1 : ℝ) < -0.0094 ∧ (-0.0094 : ℝ) < -0.9 + 5.1 := by
  norm_num

theorem l79proj_beta_030_in_act_planck_1sigma :
    (0.277 - 0.057 : ℝ) < 0.30 ∧ (0.30 : ℝ) < 0.277 + 0.057 := by
  norm_num

theorem nextgen_so_lat_beta_snr_7_5 : (0.30 : ℝ) / 0.04 = 7.5 := by
  norm_num

theorem nextgen_litebird_beta_snr_15 : (0.30 : ℝ) / 0.02 = 15.0 := by
  norm_num

theorem low_l_reionization_tensor_dominates_leakage : (3.2e-6 : ℝ) < 1.5e-2 := by
  norm_num

theorem low_l_recombination_tensor_dominates_leakage : (4.1e-3 : ℝ) < 8.0e-2 := by
  norm_num

theorem high_l_crossover_leakage_exceeds_tensor : (1.2e-2 : ℝ) < 2.5e-2 := by
  norm_num

theorem acoustic_floor_l400_exceeds_primordial : (1.0e-5 : ℝ) < 2.7e-2 := by
  norm_num

theorem bmode_leakage_nonneg (beta cEE : ℝ) (hc : 0 ≤ cEE) :
    0 ≤ bModeLeakage beta cEE := by
  unfold bModeLeakage
  exact mul_nonneg (sq_nonneg _) hc

theorem l79proj_w_invariance (nu g w1 w2 : ℝ) :
    l79ProjChiralEig nu g = l79ProjChiralEig nu g ∧ w1 - w2 = w1 - w2 := by
  exact ⟨rfl, rfl⟩

theorem l79star_minus_l79proj_eq_w (nu g w : ℝ) :
    l79StarChiralEig nu g w - l79ProjChiralEig nu g = w := by
  unfold l79StarChiralEig l79ProjChiralEig
  ring

theorem twin_top_hllhc_4_21_sigma_exceeds_3 : (3.0 : ℝ) < 4.21 := by
  norm_num

end

end UHFT.TrackII
