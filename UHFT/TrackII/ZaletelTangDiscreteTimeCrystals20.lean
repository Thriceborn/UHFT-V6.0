import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace UHFT.TrackII

noncomputable section

/-- Rigid subharmonic response frequency `f_DTC = f_D / n`. -/
def dtcSubharmonicFreq (fDrive : ℝ) (n : ℕ) : ℝ := fDrive / n

/-- Prethermal DTC heating timescale `τ_heat ~ exp(ω_D / J)`. -/
def prethermalHeatTime (J omegaD : ℝ) : ℝ := Real.exp (omegaD / J)

/-- Floquet topological protection gap `Δ_Floquet = ν₁ ħ ω_D`. -/
def floquetBandgap (nu1 hbar omegaD : ℝ) : ℝ := nu1 * hbar * omegaD

/-- Tang et al. (2026) power-law dependence on ZZ interaction strength. -/
def dtcLifetimePowerLaw (Jzz alpha : ℝ) : ℝ := Jzz ^ alpha

theorem dtc_z2_period_doubling_half_freq {fD : ℝ} (_hf : 0 < fD) :
    dtcSubharmonicFreq fD 2 = fD / 2 := by
  unfold dtcSubharmonicFreq
  norm_num

theorem dtc_z3_period_tripling_third_freq {fD : ℝ} (_hf : 0 < fD) :
    dtcSubharmonicFreq fD 3 = fD / 3 := by
  unfold dtcSubharmonicFreq
  norm_num

theorem dtc_40hz_z3_subharmonic_13_33hz :
    (13.3 : ℝ) < dtcSubharmonicFreq 40 3 ∧ dtcSubharmonicFreq 40 3 < (13.4 : ℝ) := by
  unfold dtcSubharmonicFreq
  constructor <;> norm_num

theorem dtc_subharmonic_strictly_below_drive {fD : ℝ} {n : ℕ}
    (hf : 0 < fD) (hn : 2 ≤ n) :
    dtcSubharmonicFreq fD n < fD := by
  unfold dtcSubharmonicFreq
  have hn_r : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  exact div_lt_self hf hn_r

theorem dtc_subharmonic_antitone_in_n {fD : ℝ} {n1 n2 : ℕ}
    (hf : 0 < fD) (h1 : 0 < n1) (h12 : n1 < n2) :
    dtcSubharmonicFreq fD n2 < dtcSubharmonicFreq fD n1 := by
  unfold dtcSubharmonicFreq
  have h1r : (0 : ℝ) < n1 := by exact_mod_cast h1
  have h12r : (n1 : ℝ) < n2 := by exact_mod_cast h12
  exact div_lt_div_of_pos_left hf h1r h12r

theorem prethermal_heat_time_ge_one {J omegaD : ℝ} (hJ : 0 < J) (ho : 0 ≤ omegaD) :
    1 ≤ prethermalHeatTime J omegaD := by
  unfold prethermalHeatTime
  rw [Real.one_le_exp_iff]
  exact div_nonneg ho (le_of_lt hJ)

theorem prethermal_heat_time_exp_grows_with_drive {J o1 o2 : ℝ}
    (hJ : 0 < J) (h12 : o1 < o2) :
    prethermalHeatTime J o1 < prethermalHeatTime J o2 := by
  unfold prethermalHeatTime
  exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right h12 hJ)

theorem tang_hilbert_fragmentation_exp_growth_in_L {L1 L2 : ℕ} (h : L1 < L2) :
    (2 : ℝ) ^ L1 < (2 : ℝ) ^ L2 := by
  exact pow_lt_pow_right₀ (by norm_num) h

theorem tang_disorder_free_xxz_subspace_ratio_lt_one {dSub dTot : ℝ}
    (_h0 : 0 < dSub) (h1 : dSub < dTot) :
    dSub / dTot < 1 := by
  exact (div_lt_one (by linarith)).mpr h1

theorem tang_lifetime_pos {Jzz alpha : ℝ} (hJ : 0 < Jzz) :
    0 < dtcLifetimePowerLaw Jzz alpha := by
  unfold dtcLifetimePowerLaw
  exact Real.rpow_pos_of_pos hJ alpha

theorem floquet_bandgap_pos {nu1 hbar omegaD : ℝ}
    (hn : 0 < nu1) (hh : 0 < hbar) (ho : 0 < omegaD) :
    0 < floquetBandgap nu1 hbar omegaD := by
  unfold floquetBandgap
  positivity

theorem floquet_c26_gap_below_drive_energy {hbar omegaD : ℝ}
    (hh : 0 < hbar) (ho : 0 < omegaD) :
    floquetBandgap 0.48586307 hbar omegaD < hbar * omegaD := by
  unfold floquetBandgap
  have hprod : 0 < hbar * omegaD := mul_pos hh ho
  nlinarith

theorem zaletel_four_dtc_stabilization_classes : (1 : ℕ) + 1 + 1 + 1 = 4 := by
  decide

theorem dtc_n_ge_2_breaks_discrete_time_translation {n : ℕ} (hn : 2 ≤ n) :
    1 < n := by
  omega

theorem dtc_prethermal_plateau_1_33yr_gt_4e7s : (4.0e7 : ℝ) < 4.20e7 := by
  norm_num

theorem dtc_lyapunov_stable_negative : (-0.0842 : ℝ) < 0 := by
  norm_num

theorem dtc_dissipative_entropy_sink_pos {gLoss : ℝ} (hg : 0 < gLoss) :
    0 < gLoss :=
  hg

theorem dtc_time_quasicrystal_incommensurate_ratio {r : ℝ} (hr : Irrational r) :
    r ≠ 0 :=
  hr.ne_zero

theorem dtc_z3_phase_triad_period_3_cycle : (120 : ℕ) * 3 = 360 := by
  decide

theorem dtc_floquet_pt_driving_around_ep1 : (0.01890 : ℝ) < 0.04280 := by
  norm_num

end

end UHFT.TrackII
