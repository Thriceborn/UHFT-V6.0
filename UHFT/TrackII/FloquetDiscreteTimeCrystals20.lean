import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace UHFT.TrackII
noncomputable section

/-- Drive period T = 2π / ω. -/
def floquetPeriod (omega : ℝ) : ℝ := 2 * Real.pi / omega

/-- Subharmonic response period n T (n ≥ 2 for DTC). -/
def subharmonicPeriod (n : ℕ) (T : ℝ) : ℝ := (n : ℝ) * T

/-- Subharmonic frequency ω / n. -/
def subharmonicFreq (n : ℕ) (omega : ℝ) : ℝ := omega / (n : ℝ)

/-- π-paired / ℤ_n Floquet quasienergy splitting Δε = 2π / (n T). -/
def quasienergyGap (T : ℝ) (n : ℕ) : ℝ := 2 * Real.pi / ((n : ℝ) * T)

/-- Full spin-1/2 Hilbert space dimension 2^L. -/
def hilbertSpaceDim (L : ℕ) : ℕ := 2 ^ L

/-- Two-time stroboscopic autocorrelation ⟨Z(0) Z(T)⟩. -/
def dtcOrderParameter (m0 mT : ℝ) : ℝ := m0 * mT

/-- Exponentially long prethermalization heating timescale τ_* ~ exp(ω / J). -/
def prethermalHeatingTime (J omega : ℝ) : ℝ := Real.exp (omega / J)

theorem floquet_period_pos {omega : ℝ} (hw : 0 < omega) : 0 < floquetPeriod omega := by
  unfold floquetPeriod
  exact div_pos (by positivity [Real.pi_pos]) hw

theorem subharmonic_period_gt_drive {n : ℕ} {T : ℝ} (hn : 2 ≤ n) (hT : 0 < T) :
    T < subharmonicPeriod n T := by
  unfold subharmonicPeriod
  have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  nlinarith

theorem subharmonic_freq_lt_drive {n : ℕ} {omega : ℝ} (hn : 2 ≤ n) (hw : 0 < omega) :
    subharmonicFreq n omega < omega := by
  unfold subharmonicFreq
  have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  exact div_lt_self hw hnR

theorem period_doubling_half_freq (omega : ℝ) :
    subharmonicFreq 2 omega = omega / 2 := by
  unfold subharmonicFreq
  norm_num

theorem period_doubling_twice_period (T : ℝ) :
    subharmonicPeriod 2 T = 2 * T := by
  unfold subharmonicPeriod
  norm_num

theorem subharmonic_freq_period_product {n : ℕ} {omega : ℝ} (hn : 1 ≤ n) (hw : 0 < omega) :
    subharmonicFreq n omega * subharmonicPeriod n (floquetPeriod omega) = 2 * Real.pi := by
  unfold subharmonicFreq subharmonicPeriod floquetPeriod
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hw0 : omega ≠ 0 := ne_of_gt hw
  field_simp [hnR, hw0]

theorem quasienergy_gap_pos {T : ℝ} {n : ℕ} (hT : 0 < T) (hn : 1 ≤ n) :
    0 < quasienergyGap T n := by
  unfold quasienergyGap
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  positivity

theorem quasienergy_pi_pairing_at_n2 {T : ℝ} (hT : 0 < T) :
    quasienergyGap T 2 = Real.pi / T := by
  unfold quasienergyGap
  have hT0 : T ≠ 0 := ne_of_gt hT
  push_cast
  field_simp [hT0]

theorem prethermal_heating_time_pos (J omega : ℝ) :
    0 < prethermalHeatingTime J omega := by
  unfold prethermalHeatingTime
  exact Real.exp_pos _

theorem prethermal_heating_time_gt_one {J omega : ℝ} (hJ : 0 < J) (hw : 0 < omega) :
    1 < prethermalHeatingTime J omega := by
  unfold prethermalHeatingTime
  exact Real.one_lt_exp_iff.mpr (div_pos hw hJ)

theorem prethermal_heating_time_monotone_omega {J omega1 omega2 : ℝ}
    (hJ : 0 < J) (h12 : omega1 < omega2) :
    prethermalHeatingTime J omega1 < prethermalHeatingTime J omega2 := by
  unfold prethermalHeatingTime
  exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right h12 hJ)

theorem dtc_period_doubled_alternating_sign {m : ℝ} (hm : 0 < m) :
    dtcOrderParameter m (-m) < 0 := by
  unfold dtcOrderParameter
  nlinarith

theorem dtc_two_period_revival {m : ℝ} (hm : 0 < m) :
    0 < dtcOrderParameter m m := by
  unfold dtcOrderParameter
  nlinarith

theorem hilbert_dim_strictly_exponential (L : ℕ) :
    L < hilbertSpaceDim L := by
  unfold hilbertSpaceDim
  exact Nat.lt_pow_self (by norm_num)

theorem strong_fragmentation_ratio_vanishes {D_max L : ℕ}
    (hbound : (D_max : ℝ) ≤ (1.5 : ℝ) ^ L) (hL : 1 ≤ L) :
    (D_max : ℝ) / (hilbertSpaceDim L : ℝ) ≤ ((3 : ℝ) / 4) ^ L := by
  unfold hilbertSpaceDim
  have hpos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
  have hdiv : (D_max : ℝ) / ((2 ^ L : ℕ) : ℝ) ≤ (1.5 : ℝ) ^ L / ((2 ^ L : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hbound (le_of_lt hpos)
  have heq : (1.5 : ℝ) ^ L / ((2 ^ L : ℕ) : ℝ) = ((3 : ℝ) / 4) ^ L := by
    push_cast
    rw [← div_pow]
    norm_num
  exact hdiv.trans_eq heq

theorem strong_fragmentation_ratio_lt_one {D_max L : ℕ}
    (hbound : (D_max : ℝ) ≤ (1.5 : ℝ) ^ L) (hL : 1 ≤ L) :
    (D_max : ℝ) / (hilbertSpaceDim L : ℝ) < 1 := by
  have h1 := strong_fragmentation_ratio_vanishes hbound hL
  have h2 : ((3 : ℝ) / 4) ^ L < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  exact lt_of_le_of_lt h1 h2

theorem stroboscopic_unitary_norm_preserved {U_norm : ℝ} (hU : U_norm = 1) (k : ℕ) :
    U_norm ^ k = 1 := by
  rw [hU, one_pow]

theorem floquet_zone_wrap_period (omega : ℝ) (k : ℤ) :
    omega + (k : ℝ) * omega = (1 + (k : ℝ)) * omega := by
  ring

theorem dtc_robustness_epsilon_window {eps eta : ℝ} (heps : 0 ≤ eps) (h : eps < eta) :
    0 < eta - eps := by
  linarith

theorem z2_parity_involution (s : ℝ) : -(-s) = s := by
  ring

end
end UHFT.TrackII
