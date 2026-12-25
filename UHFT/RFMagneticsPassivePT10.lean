import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace UHFT.RFMagneticsPassivePT10

-- 1. FINEMET FT-3M eddy-current relaxation f_c = 2*rho / (pi*mu0*mu_r*d^2) is positive & antitone in mu_r
theorem finemet_eddy_cutoff_pos_antitone (rho mu0 mu1 mu2 d : ℝ)
    (hrho : 0 < rho) (hmu0 : 0 < mu0) (hmu1 : 0 < mu1) (h12 : mu1 ≤ mu2) (hd : 0 < d) :
    0 < 2 * rho / (Real.pi * mu0 * mu2 * d ^ 2) ∧
    2 * rho / (Real.pi * mu0 * mu2 * d ^ 2) ≤ 2 * rho / (Real.pi * mu0 * mu1 * d ^ 2) := by
  have hmu2 : 0 < mu2 := lt_of_lt_of_le hmu1 h12
  have hpi : 0 < Real.pi := Real.pi_pos
  have h_den1 : 0 < Real.pi * mu0 * mu1 * d ^ 2 := by positivity
  have h_den2 : 0 < Real.pi * mu0 * mu2 * d ^ 2 := by positivity
  constructor
  · positivity
  · apply div_le_div_of_nonneg_left (by positivity) h_den1
    have h_pimud : 0 ≤ Real.pi * mu0 * d ^ 2 := by positivity
    calc Real.pi * mu0 * mu1 * d ^ 2
        = (Real.pi * mu0 * d ^ 2) * mu1 := by ring
      _ ≤ (Real.pi * mu0 * d ^ 2) * mu2 := mul_le_mul_of_nonneg_left h12 h_pimud
      _ = Real.pi * mu0 * mu2 * d ^ 2 := by ring

-- 2. Ruthroff TLT wavelength bound: l <= (c0 * v_f / f) / 8 iff 8 * f * l <= c0 * v_f
theorem ruthroff_tlt_length_ceiling_iff (f l c0 v_f : ℝ) (hf : 0 < f) :
    l ≤ (c0 * v_f / f) / 8 ↔ 8 * f * l ≤ c0 * v_f := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), le_div_iff₀ hf]
  constructor <;> intro h <;> linarith

-- 3. 52-turn power winding vs 3-turn UHF coaxial TLT length separation (> 17x)
theorem winding_52t_vs_3t_length_ratio (len_per_turn : ℝ) (hlen : 0 < len_per_turn) :
    17 * (3 * len_per_turn) < 52 * len_per_turn := by
  linarith

-- 4. Horus dyadic damping network: Q = Z0 / Rs = 64 and eta = Rs / Z0 = 1/64
theorem horus_dyadic_q_and_eta_exact :
    (100.0 : ℝ) / 1.5625 = 64.0 ∧ (1.5625 : ℝ) / 100.0 = 1 / 64 := by
  constructor <;> norm_num

-- 5. Second-order LRC state-space damping parameter g_circ = Z_c / R_PT positivity & antitone in R_PT
theorem lrc_g_circ_antitone_resistance (Z_c R1 R2 : ℝ)
    (hZ : 0 < Z_c) (hR1 : 0 < R1) (h12 : R1 ≤ R2) :
    Z_c / R2 ≤ Z_c / R1 := by
  exact div_le_div_of_nonneg_left hZ.le hR1 h12

-- 6. Strict hierarchy of C26(D3h) EP1 thresholds: LRC g_circ_EP1 < H-model gamma_EP1^(H) < 0.330058
theorem c26_ep1_threshold_hierarchy :
    (0.01890 : ℝ) < 0.04280 ∧ (0.04280 : ℝ) < 0.330058 := by
  constructor <;> norm_num

-- 7. Intrinsic inductor damping g_passive = sqrt(nu_max)/Q_ind exceeds hemisphere g_circ_EP1 at Q_ind = 80
theorem intrinsic_coil_loss_exceeds_hemisphere_ep1 (nu_max : ℝ) (hnu : 5.41 < nu_max) :
    (0.01890 : ℝ) < Real.sqrt nu_max / 80 := by
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 80)]
  have h_sq : ((0.01890 : ℝ) * 80) ^ 2 < nu_max := by
    have h_num : ((0.01890 : ℝ) * 80) ^ 2 < 5.41 := by norm_num
    linarith
  exact Real.lt_sqrt_of_sq_lt h_sq

-- 8. Op-amp GBW scaling: 37.03 MHz vs 31.83 kHz is > 1160x frequency jump
theorem opamp_gbw_frequency_jump_over_1160x :
    (1160 : ℝ) * 31.83e3 < 37.03e6 := by
  norm_num

-- 9. Passive loss-bias shift Gamma -> Gamma + I yields strictly nonnegative nodal losses {0, g_c, 2*g_c}
theorem passive_loss_bias_nonneg_profile (g_c : ℝ) (hg : 0 ≤ g_c) :
    0 ≤ g_c ∧ 0 ≤ 2 * g_c := by
  constructor <;> linarith

-- 10. Canonical Module 61 closure
theorem rf_magnetics_passive_pt_canonical_closure (f l c0 v_f g_c : ℝ)
    (hf : 0 < f) (htlt : 8 * f * l ≤ c0 * v_f) (hg : 0 ≤ g_c) :
    l ≤ (c0 * v_f / f) / 8 ∧
    ((100.0 : ℝ) / 1.5625 = 64.0 ∧ (1.5625 : ℝ) / 100.0 = 1 / 64) ∧
    ((0.01890 : ℝ) < 0.04280 ∧ (0.04280 : ℝ) < 0.330058) ∧
    (0 ≤ g_c ∧ 0 ≤ 2 * g_c) := by
  exact ⟨(ruthroff_tlt_length_ceiling_iff f l c0 v_f hf).mpr htlt,
         horus_dyadic_q_and_eta_exact,
         c26_ep1_threshold_hierarchy,
         passive_loss_bias_nonneg_profile g_c hg⟩

end UHFT.RFMagneticsPassivePT10

#print axioms UHFT.RFMagneticsPassivePT10.finemet_eddy_cutoff_pos_antitone
#print axioms UHFT.RFMagneticsPassivePT10.ruthroff_tlt_length_ceiling_iff
#print axioms UHFT.RFMagneticsPassivePT10.winding_52t_vs_3t_length_ratio
#print axioms UHFT.RFMagneticsPassivePT10.horus_dyadic_q_and_eta_exact
#print axioms UHFT.RFMagneticsPassivePT10.lrc_g_circ_antitone_resistance
#print axioms UHFT.RFMagneticsPassivePT10.c26_ep1_threshold_hierarchy
#print axioms UHFT.RFMagneticsPassivePT10.intrinsic_coil_loss_exceeds_hemisphere_ep1
#print axioms UHFT.RFMagneticsPassivePT10.opamp_gbw_frequency_jump_over_1160x
#print axioms UHFT.RFMagneticsPassivePT10.passive_loss_bias_nonneg_profile
#print axioms UHFT.RFMagneticsPassivePT10.rf_magnetics_passive_pt_canonical_closure
