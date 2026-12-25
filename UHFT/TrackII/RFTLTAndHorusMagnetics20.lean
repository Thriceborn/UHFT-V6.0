import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1–4. Horus dyadic damping on 52:15 Möbius FINEMET toroid (Embodiment 1A). -/
theorem horus_dyadic_Q_exact : (100 : ℝ) / 1.5625 = 64 := by
  norm_num

theorem horus_dyadic_rs_power_of_two : (1.5625 : ℝ) = 100 / (2 ^ 6 : ℝ) := by
  norm_num

theorem mobius_common_mode_flux_zero (Phi_A Phi_B : ℝ) (h : Phi_B = -Phi_A) :
    Phi_A + Phi_B = 0 := by
  linarith

theorem finemet_eddy_cutoff_bracket : (23.5e3 : ℝ) < 50.0e3 ∧ (50.0e3 : ℝ) < 10.0e6 := by
  constructor <;> norm_num

/-- 5–8. UHF miniature coaxial TLT balun (Embodiment 1B): Ruthroff λ_g / 8 & CMRR bounds. -/
theorem ruthroff_max_length_monotone {f₁ f₂ c vf : ℝ}
    (hf1 : 0 < f₁) (hf12 : f₁ < f₂) (hc : 0 < c) (hvf : 0 < vf) :
    c * vf / (8 * f₂) < c * vf / (8 * f₁) := by
  have hnum : 0 < c * vf := mul_pos hc hvf
  have hden1 : 0 < 8 * f₁ := by linarith
  have hden : 8 * f₁ < 8 * f₂ := by linarith
  exact div_lt_div_of_pos_left hnum hden1 hden

theorem uhf_tlt_cmrr_linear_ratio_gt_850 : (10 : ℝ) ^ ((58.6 : ℝ) / 20) > 850 := by
  have h197 : (1.97 : ℝ) < (10 : ℝ) ^ ((3 : ℝ) / 10) := by
    have hp : (1.97 : ℝ) ^ (10 : ℕ) < ((10 : ℝ) ^ ((3 : ℝ) / 10)) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast ((10 : ℝ) ^ ((3 : ℝ) / 10)) 10,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      have he : ((3 : ℝ) / 10) * (10 : ℕ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [he, Real.rpow_natCast]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 10 (by positivity) hp
  have hpow : (850 : ℝ) ^ (10 : ℕ) < ((10 : ℝ) ^ ((58.6 : ℝ) / 20)) ^ (10 : ℕ) := by
    have hmul : (850 : ℝ) ^ (10 : ℕ) < (1.97 : ℝ) * (10 : ℝ) ^ (29 : ℕ) := by norm_num
    have hten : (1.97 : ℝ) * (10 : ℝ) ^ (29 : ℕ) <
        (10 : ℝ) ^ ((3 : ℝ) / 10) * (10 : ℝ) ^ (29 : ℕ) :=
      mul_lt_mul_of_pos_right h197 (by positivity)
    have hrhs : (10 : ℝ) ^ ((3 : ℝ) / 10) * (10 : ℝ) ^ (29 : ℕ) =
        ((10 : ℝ) ^ ((58.6 : ℝ) / 20)) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 29,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 10),
          ← Real.rpow_natCast ((10 : ℝ) ^ ((58.6 : ℝ) / 20)) 10,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      congr 1
      norm_num
    linarith [hmul, hten, hrhs]
  exact lt_of_pow_lt_pow_left₀ 10 (by positivity) hpow

theorem uhf_tlt_3turn_length_le_3cm (d_turn : ℝ) (h : d_turn ≤ 0.01) : 3 * d_turn ≤ 0.03 := by
  linarith

theorem uhf_tlt_operating_band_ratio : (1.0e9 : ℝ) / 10.0e6 = 100 := by
  norm_num

/-- 9–12. Testbed 2A (15.9155 MHz, 1 μH / 100 pF) & Testbed 2B (15.9155 kHz, 1 mH / 100 nF). -/
theorem testbed2A_lc_product_exact : (1.0e-6 : ℝ) * 100.0e-12 = 1.0e-16 := by
  norm_num

theorem testbed2B_lc_product_exact : (1.0e-3 : ℝ) * 100.0e-9 = 1.0e-10 := by
  norm_num

theorem testbed2A_f0_bracket :
    (15.915e6 : ℝ) < 1 / (2 * Real.pi * 1.0e-8) ∧ 1 / (2 * Real.pi * 1.0e-8) < (15.916e6 : ℝ) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  constructor
  · have hden : 2 * Real.pi * 1.0e-8 < 2 * (3.141593 : ℝ) * 1.0e-8 := by linarith
    have hinv : 1 / (2 * (3.141593 : ℝ) * 1.0e-8) < 1 / (2 * Real.pi * 1.0e-8) :=
      one_div_lt_one_div_of_lt (by positivity) hden
    linarith [hinv, show (15.915e6 : ℝ) < 1 / (2 * (3.141593 : ℝ) * 1.0e-8) by norm_num]
  · have hden : 2 * (3.141592 : ℝ) * 1.0e-8 < 2 * Real.pi * 1.0e-8 := by linarith
    have hinv : 1 / (2 * Real.pi * 1.0e-8) < 1 / (2 * (3.141592 : ℝ) * 1.0e-8) :=
      one_div_lt_one_div_of_lt (by positivity) hden
    linarith [hinv, show 1 / (2 * (3.141592 : ℝ) * 1.0e-8) < (15.916e6 : ℝ) by norm_num]

theorem testbed2B_to_2A_frequency_scale : (15.9155e6 : ℝ) / 15.9155e3 = 1000 := by
  norm_num

/-- 13–16. Testbed 2A eigenmode band (11.09–37.03 MHz) & passive-bias stability margin. -/
theorem testbed2A_eigenmode_band_width : (37.03 : ℝ) - 11.09 = 25.94 := by
  norm_num

theorem testbed2A_passivity_real_part_neg {γ₁ γ₂ : ℝ} (h1 : 0 < γ₁) (h2 : 0 < γ₂) :
    -(γ₁ + γ₂) < 0 := by
  linarith

theorem testbed2A_characteristic_impedance_100ohm :
    Real.sqrt ((1.0e-6 : ℝ) / 100.0e-12) = 100 := by
  rw [show (1.0e-6 : ℝ) / 100.0e-12 = (100 : ℝ) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem testbed2B_characteristic_impedance_100ohm :
    Real.sqrt ((1.0e-3 : ℝ) / 100.0e-9) = 100 := by
  rw [show (1.0e-3 : ℝ) / 100.0e-9 = (100 : ℝ) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- 17–20. VNA 2-port S-parameter passivity (|S₁₁|² + |S₂₁|² ≤ 1) & insertion-loss bounds. -/
theorem vna_passive_unitarity_bound {s11_sq s21_sq : ℝ}
    (h1 : 0 ≤ s11_sq) (h2 : 0 ≤ s21_sq) (hsum : s11_sq + s21_sq ≤ 1) :
    s11_sq ≤ 1 ∧ s21_sq ≤ 1 := by
  constructor <;> linarith

theorem vna_insertion_loss_nonneg {s21_sq : ℝ} (h0 : 0 < s21_sq) (h1 : s21_sq ≤ 1) :
    0 ≤ -10 * Real.log s21_sq / Real.log 10 := by
  have hlog_neg : Real.log s21_sq ≤ 0 := Real.log_nonpos h0.le h1
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  exact div_nonneg (by linarith) hlog10.le

theorem testbed2B_ep1_opa211_margin : (4.24e6 : ℝ) < 18.0e6 := by
  norm_num

theorem testbed2B_ep1_ad8065_margin : (4.24e6 : ℝ) < 145.0e6 := by
  norm_num

#print axioms horus_dyadic_Q_exact
#print axioms horus_dyadic_rs_power_of_two
#print axioms mobius_common_mode_flux_zero
#print axioms finemet_eddy_cutoff_bracket
#print axioms ruthroff_max_length_monotone
#print axioms uhf_tlt_cmrr_linear_ratio_gt_850
#print axioms uhf_tlt_3turn_length_le_3cm
#print axioms uhf_tlt_operating_band_ratio
#print axioms testbed2A_lc_product_exact
#print axioms testbed2B_lc_product_exact
#print axioms testbed2A_f0_bracket
#print axioms testbed2B_to_2A_frequency_scale
#print axioms testbed2A_eigenmode_band_width
#print axioms testbed2A_passivity_real_part_neg
#print axioms testbed2A_characteristic_impedance_100ohm
#print axioms testbed2B_characteristic_impedance_100ohm
#print axioms vna_passive_unitarity_bound
#print axioms vna_insertion_loss_nonneg
#print axioms testbed2B_ep1_opa211_margin
#print axioms testbed2B_ep1_ad8065_margin

end UHFT.TrackII
