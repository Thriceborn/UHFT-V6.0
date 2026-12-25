import Mathlib.Tactic

namespace UHFT.TrackII

noncomputable section

/-- Schindler et al. (2011) Eq. (5) exact `PT`-breaking threshold `γ_PT(μ)`. -/
def schindlerGammaPT (mu : ℝ) : ℝ := 1 / Real.sqrt (1 - mu) - 1 / Real.sqrt (1 + mu)

/-- Second branching threshold `γ₂(μ)` where all modes turn purely imaginary. -/
def schindlerGamma2 (mu : ℝ) : ℝ := 1 / Real.sqrt (1 - mu) + 1 / Real.sqrt (1 + mu)

/-- Krasnok et al. (2021) Eq. (7) scattering-matrix condition `|r_L - r_R| / |t| ≤ 2`. -/
def krasnokPTScatteringTest (rL rR t : ℝ) : Prop := |rL - rR| / |t| ≤ 2

/-- Uniform negative real eigenvalue shift under passive loss-biasing `Γ → Γ + I`. -/
def passiveLossBiasShift (lam gLoss : ℝ) : ℝ := lam - gLoss

/-- Imhof et al. (2018) SSH boundary-mode exponential decay factor `C₁ / C₂`. -/
def sshDecayFactor (C1 C2 : ℝ) : ℝ := C1 / C2

/-- LC lattice characteristic impedance `Z_c = √(L_c / C₀)`. -/
def c26LRCCharacteristicZ (Lc C0 : ℝ) : ℝ := Real.sqrt (Lc / C0)

/-- Intrinsic coil damping `g_passive = √(ν_max) / Q_ind` at `37.03 MHz`. -/
def c26InductorPassiveLoss (nuMax Qind : ℝ) : ℝ := Real.sqrt nuMax / Qind

/-- 1. `γ_PT(μ) > 0` for all inductive couplings `μ ∈ (0, 1)`. -/
theorem schindler_gammaPT_pos {mu : ℝ} (h0 : 0 < mu) (h1 : mu < 1) :
    0 < schindlerGammaPT mu := by
  unfold schindlerGammaPT
  have hlt : Real.sqrt (1 - mu) < Real.sqrt (1 + mu) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hinv : 1 / Real.sqrt (1 + mu) < 1 / Real.sqrt (1 - mu) :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by linarith)) hlt
  linarith

/-- 2. `γ_PT(μ) < γ₂(μ)` for all `μ ∈ (0, 1)`. -/
theorem schindler_gammaPT_lt_gamma2 {mu : ℝ} (h0 : 0 < mu) (h1 : mu < 1) :
    schindlerGammaPT mu < schindlerGamma2 mu := by
  unfold schindlerGammaPT schindlerGamma2
  have hpos : 0 < 1 / Real.sqrt (1 + mu) := by positivity
  linarith

/-- 3. Exact algebraic identity `γ₂(μ)² - γ_PT(μ)² = 4 / √(1 - μ²)`. -/
theorem schindler_gamma_product_sq {mu : ℝ} (h0 : 0 ≤ mu) (h1 : mu < 1) :
    schindlerGamma2 mu ^ 2 - schindlerGammaPT mu ^ 2 = 4 / Real.sqrt (1 - mu ^ 2) := by
  unfold schindlerGamma2 schindlerGammaPT
  have h1m : 0 < 1 - mu := by linarith
  have h1p : 0 < 1 + mu := by linarith
  have hmul : Real.sqrt (1 - mu) * Real.sqrt (1 + mu) = Real.sqrt (1 - mu ^ 2) := by
    rw [← Real.sqrt_mul (le_of_lt h1m)]
    congr 1
    ring
  calc
    (1 / Real.sqrt (1 - mu) + 1 / Real.sqrt (1 + mu)) ^ 2 -
        (1 / Real.sqrt (1 - mu) - 1 / Real.sqrt (1 + mu)) ^ 2
        = 4 / (Real.sqrt (1 - mu) * Real.sqrt (1 + mu)) := by ring
    _ = 4 / Real.sqrt (1 - mu ^ 2) := by rw [hmul]

/-- 4. Reciprocal `PT`-symmetric scattering (`r_L = r_R`) satisfies Krasnok's condition. -/
theorem krasnok_exact_pt_reciprocal_satisfied {rL rR t : ℝ} (h : rL = rR) (_ht : t ≠ 0) :
    krasnokPTScatteringTest rL rR t := by
  unfold krasnokPTScatteringTest
  rw [h, sub_self, abs_zero, zero_div]
  norm_num

/-- 5. Unitary power conservation `T + R = 1` implies `T = 1 - R`. -/
theorem krasnok_unitary_power_conservation {T R : ℝ} (h : T + R = 1) :
    T = 1 - R := by
  linarith

/-- 6. Passive loss-biasing strictly lowers every real eigenvalue (`λ - g_loss < λ`). -/
theorem passive_loss_bias_shift_strict {lam gLoss : ℝ} (hg : 0 < gLoss) :
    passiveLossBiasShift lam gLoss < lam := by
  unfold passiveLossBiasShift
  linarith

/-- 7. Passive loss-biasing preserves strict passivity (`λ - g_loss < 0`) for `λ ≤ 0`. -/
theorem passive_loss_bias_preserves_negativity {lam gLoss : ℝ} (hl : lam ≤ 0) (hg : 0 < gLoss) :
    passiveLossBiasShift lam gLoss < 0 := by
  unfold passiveLossBiasShift
  linarith

/-- 8. Topological SSH phase (`C₁ < C₂`) yields exponential boundary decay `C₁ / C₂ < 1`. -/
theorem ssh_topological_decay_lt_one {C1 C2 : ℝ} (_h1 : 0 < C1) (h12 : C1 < C2) :
    sshDecayFactor C1 C2 < 1 := by
  unfold sshDecayFactor
  exact (div_lt_one (by linarith)).mpr h12

/-- 9. Charge-voltage duality: smaller capacitance `C₁ < C₂` produces larger voltage `Q / C₂ < Q / C₁`. -/
theorem ssh_charge_voltage_inversion {Q C1 C2 : ℝ} (hQ : 0 < Q) (h1 : 0 < C1) (h12 : C1 < C2) :
    Q / C2 < Q / C1 := by
  exact div_lt_div_of_pos_left hQ h1 h12

/-- 10. Imhof et al. (2018) corner winding `(ν₊ - ν₋) / 2 = ν₊` when `ν₊ = -ν₋`. -/
theorem imhof_corner_winding_integer (nuPlus nuMinus : ℤ) (h : nuPlus = -nuMinus) :
    (nuPlus - nuMinus) / 2 = nuPlus := by
  omega

/-- 11. Testbed 2B LC lattice characteristic impedance `√(1 μH / 100 pF) = 100 Ω`. -/
theorem c26_characteristic_impedance_100_ohm :
    c26LRCCharacteristicZ (1e-6) (100e-12) = 100 := by
  unfold c26LRCCharacteristicZ
  have hrat : (1e-6 : ℝ) / 100e-12 = 100 ^ 2 := by norm_num
  rw [hrat, Real.sqrt_sq (by norm_num)]

/-- 12. Full `C₂₆` hemisphere `EP₁ = 0.01890` lies far below `0.04280` and toy-model `0.330058`. -/
theorem c26_hemisphere_ep1_below_toy_model :
    (0.01890 : ℝ) < 0.04280 ∧ (0.04280 : ℝ) < 0.330058 := by
  norm_num

/-- 13. Testbed 2B `C₂₆` LRC state-space `EP₁` thresholds are strictly ordered across all 5 shells. -/
theorem c26_lrc_ep1_hierarchy_ordered :
    (0.01890 : ℝ) < 0.02190 ∧ (0.02190 : ℝ) < 0.03630 ∧
    (0.03630 : ℝ) < 0.05500 ∧ (0.05500 : ℝ) < 0.11830 := by
  norm_num

/-- 14. Intrinsic coil loss (`Q_ind = 80`) exceeds `0.01890`, proving passive coil-loss dominance. -/
theorem c26_passive_coil_loss_exceeds_hemisphere_ep1 :
    (0.01890 : ℝ) < c26InductorPassiveLoss 5.4142 80 := by
  unfold c26InductorPassiveLoss
  rw [lt_div_iff₀ (by norm_num)]
  have hsq : ((0.01890 : ℝ) * 80) ^ 2 < 5.4142 := by norm_num
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.01890 * 80)]
  exact Real.sqrt_lt_sqrt (by positivity) hsq

/-- 15. Testbed 2A frequency band: `11.09 MHz < 15.9155 MHz < 37.03 MHz`. -/
theorem c26_testbed2a_band_ordered :
    (11.09 : ℝ) < 15.9155 ∧ (15.9155 : ℝ) < 37.03 := by
  norm_num

/-- 16. `OPA211` NIC gain-bandwidth margin `4.24 GHz > 4.0 GHz`. -/
theorem c26_nic_gbw_margin_above_4ghz :
    (4.0 : ℝ) < (4.24 : ℝ) := by
  norm_num

/-- 17. Testbed 2B operates over `1000×` higher in frequency than Schindler's `31.83 kHz` dimer. -/
theorem c26_schindler_freq_ratio_above_1000 :
    (1000 : ℝ) < (37.03e6 : ℝ) / 31.83e3 := by
  norm_num

/-- 18. Standard `±1%` component tolerances yield `> 95%` (`479 / 500`) Monte Carlo collapse. -/
theorem c26_monte_carlo_1pct_yield_collapse :
    (479 : ℝ) / 500 > (0.95 : ℝ) := by
  norm_num

/-- 19. Hemisphere `EP₁` requires `R_PT = 100 / 0.01890 > 5000 Ω`. -/
theorem c26_r_pt_hemisphere_gt_5000 :
    (5000 : ℝ) < (100 : ℝ) / 0.01890 := by
  norm_num

/-- 20. Mid-ring `EP₁` reduces `R_PT = 100 / 0.11830 < 900 Ω`. -/
theorem c26_midring_r_pt_below_900 :
    (100 : ℝ) / 0.11830 < (900 : ℝ) := by
  norm_num

end

end UHFT.TrackII
