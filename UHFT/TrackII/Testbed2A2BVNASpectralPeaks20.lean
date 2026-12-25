import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

namespace UHFT.TrackII.Testbed2A2BVNASpectralPeaks20

/-- VNA resonant frequency f(ν) = f₀ √ν. -/
noncomputable def vnaResonantFreq (f₀ ν : ℝ) : ℝ := f₀ * Real.sqrt ν

/-- Characteristic LRC tank impedance Z_c = √(L_c / C_0). -/
noncomputable def charImpedance (L_c C_0 : ℝ) : ℝ := Real.sqrt (L_c / C_0)

/-- Theorem 255.1: C₂₆ mirror-symmetric gain/neutral/loss partition 10 + 6 + 10 = 26. -/
theorem c26_mirror_partition_sum : (10 : ℕ) + 6 + 10 = 26 := by
  decide

/-- Theorem 255.2: Exact PT gain-loss balance across 10 gain, 6 neutral, 10 loss nodes. -/
theorem c26_mirror_gain_loss_balance : (10 : ℤ) * 1 + 6 * 0 + 10 * (-1) = 0 := by
  norm_num

/-- Theorem 255.3: Testbed 2A RF characteristic impedance Z_c = √(1 μH / 100 pF) = 100 Ω. -/
theorem testbed2A_char_impedance_100 : charImpedance 1e-6 100e-12 = 100 := by
  rw [charImpedance, show (1e-6 : ℝ) / 100e-12 = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Theorem 255.4: Testbed 2B audio characteristic impedance Z_c = √(1 mH / 100 nF) = 100 Ω. -/
theorem testbed2B_char_impedance_100 : charImpedance 1e-3 100e-9 = 100 := by
  rw [charImpedance, show (1e-3 : ℝ) / 100e-9 = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Theorem 255.5: Exact 1000× frequency scaling between Testbed 2A (15.9155 MHz) and 2B (15.9155 kHz). -/
theorem testbed_f0_mhz_to_khz_ratio : (15.9155e6 : ℝ) / 15.9155e3 = 1000 := by
  norm_num

/-- Theorem 255.6: Strict ordering of the 5 primary C₂₆ VNA resonant peaks (MHz / kHz). -/
theorem testbed2A_peak_ordering :
    (11.09 : ℝ) < 12.56 ∧ 12.56 < 19.28 ∧ 19.28 < 31.83 ∧ 31.83 < 37.03 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Theorem 255.7: Testbed 2B sweep span 11.09 kHz < 37.03 kHz. -/
theorem testbed2B_sweep_range_khz : (11.09 : ℝ) < 37.03 := by
  norm_num

/-- Theorem 255.8: VNA resonant frequency is strictly monotone in eigenvalue ν > 0. -/
theorem vnaResonantFreq_monotone (f₀ ν₁ ν₂ : ℝ) (hf : 0 < f₀) (h1 : 0 ≤ ν₁) (hlt : ν₁ < ν₂) :
    vnaResonantFreq f₀ ν₁ < vnaResonantFreq f₀ ν₂ := by
  simp only [vnaResonantFreq]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt h1 hlt) hf

/-- Theorem 255.9: ν₁₆ = 4 peak lies at 2 f₀ = 31.831 MHz/kHz. -/
theorem vnaResonantFreq_nu16_exact : vnaResonantFreq 15.9155 4 = 31.831 := by
  rw [vnaResonantFreq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Theorem 255.10: Fundamental A₂'' peak f(ν₁) ∈ (11.08, 11.10) MHz/kHz. -/
theorem vnaResonantFreq_nu1_bounds :
    11.08 < vnaResonantFreq 15.9155 0.48586307 ∧
      vnaResonantFreq 15.9155 0.48586308 < 11.10 := by
  have h1nn : 0 ≤ Real.sqrt 0.48586307 := Real.sqrt_nonneg _
  have h1sq : Real.sqrt 0.48586307 ^ 2 = 0.48586307 := Real.sq_sqrt (by norm_num)
  have h2nn : 0 ≤ Real.sqrt 0.48586308 := Real.sqrt_nonneg _
  have h2sq : Real.sqrt 0.48586308 ^ 2 = 0.48586308 := Real.sq_sqrt (by norm_num)
  simp only [vnaResonantFreq]
  constructor <;> nlinarith

/-- Theorem 255.11: E' doublet peak f(ν₂,₃) ∈ (12.55, 12.57) MHz/kHz. -/
theorem vnaResonantFreq_nu23_bounds :
    12.55 < vnaResonantFreq 15.9155 0.622797 ∧
      vnaResonantFreq 15.9155 0.622797 < 12.57 := by
  have hnn : 0 ≤ Real.sqrt 0.622797 := Real.sqrt_nonneg _
  have hsq : Real.sqrt 0.622797 ^ 2 = 0.622797 := Real.sq_sqrt (by norm_num)
  simp only [vnaResonantFreq]
  constructor <;> nlinarith

/-- Theorem 255.12: Maximum C₂₆ eigenvalue peak f(ν_max) ∈ (37.00, 37.06) MHz/kHz. -/
theorem vnaResonantFreq_nuMax_bounds :
    37.00 < vnaResonantFreq 15.9155 5.414214 ∧
      vnaResonantFreq 15.9155 5.414214 < 37.06 := by
  have hnn : 0 ≤ Real.sqrt 5.414214 := Real.sqrt_nonneg _
  have hsq : Real.sqrt 5.414214 ^ 2 = 5.414214 := Real.sq_sqrt (by norm_num)
  simp only [vnaResonantFreq]
  constructor <;> nlinarith

/-- Theorem 255.13: Testbed 2A passive-loss shift (-1 + γ < 0 ↔ γ < 1). -/
theorem testbed2A_passive_loss_shift (γ : ℝ) : -1 + γ < 0 ↔ γ < 1 := by
  constructor <;> intro h <;> linarith

/-- Theorem 255.14: Testbed 2B op-amp GBW (4.24 MHz) provides >100× headroom over 37.03 kHz. -/
theorem testbed2B_gbw_exceeds_sweep : (37.03e3 : ℝ) * 100 < 4.24e6 := by
  norm_num

/-- Theorem 255.15: Testbed 2B GBW-to-f₀ ratio exceeds 266×. -/
theorem testbed2B_gbw_ratio : (4.24e6 : ℝ) / 15.9155e3 > 266 := by
  norm_num

/-- Theorem 255.16: C₂₆ cubic edge count 26 × 3 / 2 = 39. -/
theorem testbed_edge_count_39 : (26 : ℕ) * 3 / 2 = 39 := by
  decide

/-- Theorem 255.17: 1% capacitor tolerance bounds on 100 pF/nF tanks [99, 101]. -/
theorem testbed_cap_tolerance_1pct :
    (100 : ℝ) * 0.99 = 99 ∧ (100 : ℝ) * 1.01 = 101 := by
  norm_num

/-- Theorem 255.18: LRC PT damping coefficient γ = Z_c / R_PT is strictly positive. -/
theorem testbed_lrc_damping_coeff_pos (Z_c R_PT : ℝ) (hZ : 0 < Z_c) (hR : 0 < R_PT) :
    0 < Z_c / R_PT :=
  div_pos hZ hR

/-- Theorem 255.19: Testbed 2A RF carrier 15.9155 MHz exceeds 1 MHz passive threshold. -/
theorem testbed2A_no_active_nic_band : (15.9155e6 : ℝ) > 1e6 := by
  norm_num

/-- Theorem 255.20: General ν = 4 doubling law f(4) = 2 f₀. -/
theorem testbed_nu16_is_double_f0 (f₀ : ℝ) : vnaResonantFreq f₀ 4 = 2 * f₀ := by
  rw [vnaResonantFreq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

#print axioms c26_mirror_partition_sum
#print axioms c26_mirror_gain_loss_balance
#print axioms testbed2A_char_impedance_100
#print axioms testbed2B_char_impedance_100
#print axioms testbed_f0_mhz_to_khz_ratio
#print axioms testbed2A_peak_ordering
#print axioms testbed2B_sweep_range_khz
#print axioms vnaResonantFreq_monotone
#print axioms vnaResonantFreq_nu16_exact
#print axioms vnaResonantFreq_nu1_bounds
#print axioms vnaResonantFreq_nu23_bounds
#print axioms vnaResonantFreq_nuMax_bounds
#print axioms testbed2A_passive_loss_shift
#print axioms testbed2B_gbw_exceeds_sweep
#print axioms testbed2B_gbw_ratio
#print axioms testbed_edge_count_39
#print axioms testbed_cap_tolerance_1pct
#print axioms testbed_lrc_damping_coeff_pos
#print axioms testbed2A_no_active_nic_band
#print axioms testbed_nu16_is_double_f0

end UHFT.TrackII.Testbed2A2BVNASpectralPeaks20
