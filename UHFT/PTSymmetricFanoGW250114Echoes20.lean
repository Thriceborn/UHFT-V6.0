import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace UHFT.PTSymmetricFanoGW250114Echoes20

noncomputable def ptEigenDiff (kappa gamma : ℝ) : ℝ :=
  2 * Real.sqrt (kappa ^ 2 - gamma ^ 2)

noncomputable def fanoProfile (q eps : ℝ) : ℝ :=
  (q + eps) ^ 2 / (1 + eps ^ 2)

noncomputable def fanoAsymmetry (kappa gamma : ℝ) : ℝ :=
  kappa / Real.sqrt (kappa ^ 2 - gamma ^ 2)

noncomputable def reflectedEnergyFraction (Rs : ℝ) : ℝ :=
  Rs ^ 2

noncomputable def echoCombFreq (deltaT : ℝ) : ℝ :=
  1 / deltaT

noncomputable def ptBrokenImSplitting (kappa gamma : ℝ) : ℝ :=
  2 * Real.sqrt (gamma ^ 2 - kappa ^ 2)

noncomputable def echoHarmonicFreq (n : ℕ) (deltaT : ℝ) : ℝ :=
  (n : ℝ) * echoCombFreq deltaT

-- 1. In the Hermitian limit (gamma = 0, 0 <= kappa), the PT-symmetric eigenvalue splitting
--    equals 2 * kappa
theorem pt_hermitian_splitting_exact (kappa : ℝ) (hk : 0 ≤ kappa) :
    ptEigenDiff kappa 0 = 2 * kappa := by
  unfold ptEigenDiff
  rw [show kappa ^ 2 - (0 : ℝ) ^ 2 = kappa ^ 2 by ring, Real.sqrt_sq hk]

-- 2. At the Exceptional Point (gamma = kappa), the two PT-symmetric eigenvalues coalesce
--    identically (ptEigenDiff kappa kappa = 0)
theorem pt_exceptional_point_coalescence (kappa : ℝ) :
    ptEigenDiff kappa kappa = 0 := by
  unfold ptEigenDiff
  rw [sub_self, Real.sqrt_zero, mul_zero]

-- 3. In the sub-critical PT-unbroken regime (0 <= gamma < kappa), eigenvalue splitting
--    is strictly positive
theorem pt_subcritical_splitting_pos (kappa gamma : ℝ) (hg : 0 ≤ gamma) (hlt : gamma < kappa) :
    0 < ptEigenDiff kappa gamma := by
  unfold ptEigenDiff
  have hdiff : 0 < kappa ^ 2 - gamma ^ 2 := by nlinarith
  have hsq : 0 < Real.sqrt (kappa ^ 2 - gamma ^ 2) := Real.sqrt_pos.mpr hdiff
  positivity

-- 4. The Fano transmission profile (q + eps)^2 / (1 + eps^2) is always non-negative
--    and vanishes identically at the anti-resonance notch eps = -q
theorem fano_anti_resonance_null (q eps : ℝ) :
    0 ≤ fanoProfile q eps ∧ fanoProfile q (-q) = 0 := by
  unfold fanoProfile
  constructor
  · positivity
  · rw [add_neg_cancel, sq, zero_mul, zero_div]

-- 5. GW250114 near-horizon reflectivity bound: any surface reflectivity |R_s| < 0.059
--    implies a reflected gravitational-wave energy fraction |R_s|^2 < 0.004 (< 0.4%)
theorem gw250114_reflected_energy_bound (Rs : ℝ) (hRs : |Rs| < 0.059) :
    0 ≤ reflectedEnergyFraction Rs ∧ reflectedEnergyFraction Rs < 0.004 := by
  unfold reflectedEnergyFraction
  constructor
  · exact sq_nonneg Rs
  · have hsq : Rs ^ 2 = |Rs| ^ 2 := (sq_abs Rs).symm
    rw [hsq]
    have h0 : 0 ≤ |Rs| := abs_nonneg Rs
    nlinarith

-- 6. In the Hermitian limit (gamma = 0, kappa > 0), the Fano asymmetry parameter equals 1
theorem fano_asymmetry_hermitian_unit (kappa : ℝ) (hk : 0 < kappa) :
    fanoAsymmetry kappa 0 = 1 := by
  unfold fanoAsymmetry
  rw [show kappa ^ 2 - (0 : ℝ) ^ 2 = kappa ^ 2 by ring, Real.sqrt_sq hk.le, div_self hk.ne']

-- 7. In the sub-critical PT-unbroken regime (0 <= gamma < kappa), Fano asymmetry is >= 1
theorem fano_asymmetry_ge_one (kappa gamma : ℝ) (hg : 0 ≤ gamma) (hlt : gamma < kappa) :
    1 ≤ fanoAsymmetry kappa gamma := by
  unfold fanoAsymmetry
  have hdiff : 0 < kappa ^ 2 - gamma ^ 2 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (kappa ^ 2 - gamma ^ 2) := Real.sqrt_pos.mpr hdiff
  have hle : Real.sqrt (kappa ^ 2 - gamma ^ 2) ≤ kappa := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  exact (one_le_div hsq_pos).mpr hle

-- 8. Raising gain/loss 0 <= gamma1 < gamma2 < kappa strictly increases Fano asymmetry
--    as the system approaches the Exceptional Point
theorem fano_asymmetry_monotone_gamma (kappa gamma1 gamma2 : ℝ)
    (hg1 : 0 ≤ gamma1) (hlt12 : gamma1 < gamma2) (hlt2k : gamma2 < kappa) :
    fanoAsymmetry kappa gamma1 < fanoAsymmetry kappa gamma2 := by
  unfold fanoAsymmetry
  have hkappa : 0 < kappa := by linarith
  have hdiff2 : 0 < kappa ^ 2 - gamma2 ^ 2 := by nlinarith
  have hdiff_lt : kappa ^ 2 - gamma2 ^ 2 < kappa ^ 2 - gamma1 ^ 2 := by nlinarith
  have hsq2 : 0 < Real.sqrt (kappa ^ 2 - gamma2 ^ 2) := Real.sqrt_pos.mpr hdiff2
  have hsq_lt : Real.sqrt (kappa ^ 2 - gamma2 ^ 2) < Real.sqrt (kappa ^ 2 - gamma1 ^ 2) :=
    Real.sqrt_lt_sqrt hdiff2.le hdiff_lt
  exact div_lt_div_of_pos_left hkappa hsq2 hsq_lt

-- 9. Near-horizon barrier flux conservation (R_BH_sq + Gamma = 1 with 0 <= Gamma):
--    the reflected flux R_BH_sq <= 1, and any positive horizon absorption (Gamma > 0)
--    strictly bounds R_BH_sq < 1
theorem gw_barrier_flux_conservation (R_BH_sq Gamma : ℝ)
    (hcons : R_BH_sq + Gamma = 1) (hG : 0 ≤ Gamma) :
    R_BH_sq ≤ 1 ∧ (0 < Gamma → R_BH_sq < 1) := by
  constructor
  · linarith
  · intro hpos
    linarith

-- 10. GW250114 30 M_sun echo comb spacing: for echo delay deltaT = 0.10124 s (101.24 ms),
--     the fundamental comb frequency 1 / deltaT lies strictly in (9.87, 9.89) Hz
theorem gw250114_echo_comb_spacing :
    (9.87 : ℝ) < echoCombFreq 0.10124 ∧ echoCombFreq 0.10124 < 9.89 := by
  unfold echoCombFreq
  constructor <;> norm_num

-- 11. In the PT-broken regime above the Exceptional Point (0 <= kappa < gamma),
--     the imaginary-part eigenvalue splitting 2 * sqrt(gamma^2 - kappa^2) is strictly positive
theorem pt_broken_regime_im_splitting_pos (kappa gamma : ℝ)
    (hk : 0 ≤ kappa) (hlt : kappa < gamma) :
    0 < ptBrokenImSplitting kappa gamma := by
  unfold ptBrokenImSplitting
  have hdiff : 0 < gamma ^ 2 - kappa ^ 2 := by nlinarith
  have hsq : 0 < Real.sqrt (gamma ^ 2 - kappa ^ 2) := Real.sqrt_pos.mpr hdiff
  positivity

-- 12. Linear scaling of PT-symmetric eigenvalue splitting under (kappa, gamma) |-> (c * kappa, c * gamma)
--     for any scale factor c >= 0
theorem pt_eigen_diff_scale (c kappa gamma : ℝ) (hc : 0 ≤ c) :
    ptEigenDiff (c * kappa) (c * gamma) = c * ptEigenDiff kappa gamma := by
  unfold ptEigenDiff
  have hsq : Real.sqrt ((c * kappa) ^ 2 - (c * gamma) ^ 2) = c * Real.sqrt (kappa ^ 2 - gamma ^ 2) := by
    rw [show (c * kappa) ^ 2 - (c * gamma) ^ 2 = c ^ 2 * (kappa ^ 2 - gamma ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  rw [hsq]
  ring

-- 13. Exact Fano resonance maximum: at detuning eps = 1 / q (with q != 0),
--     the Fano transmission profile reaches q^2 + 1
theorem fano_peak_at_reciprocal_q (q : ℝ) (hq : q ≠ 0) :
    fanoProfile q (1 / q) = q ^ 2 + 1 := by
  unfold fanoProfile
  have hden : 1 + (1 / q) ^ 2 ≠ 0 := by positivity
  field_simp [hq, hden]

-- 14. Successive harmonics of the GW echo comb are separated by constant spacing 1 / deltaT
--     and strictly increase with harmonic index n for deltaT > 0
theorem echo_comb_harmonic_spacing (n : ℕ) (deltaT : ℝ) (hdt : 0 < deltaT) :
    echoHarmonicFreq (n + 1) deltaT - echoHarmonicFreq n deltaT = echoCombFreq deltaT ∧
      echoHarmonicFreq n deltaT < echoHarmonicFreq (n + 1) deltaT := by
  unfold echoHarmonicFreq echoCombFreq
  have hdiff : ((n + 1 : ℕ) : ℝ) * (1 / deltaT) - (n : ℝ) * (1 / deltaT) = 1 / deltaT := by
    push_cast
    ring
  refine ⟨hdiff, ?_⟩
  have hpos : 0 < 1 / deltaT := div_pos one_pos hdt
  linarith

-- 15. Increasing near-horizon absorption Gamma1 < Gamma2 strictly reduces reflected GW flux
--     under barrier flux conservation R_BH_sq + Gamma = 1
theorem gw250114_reflectivity_antitone_flux (R1 R2 G1 G2 : ℝ)
    (h1 : R1 + G1 = 1) (h2 : R2 + G2 = 1) (hlt : G1 < G2) :
    R2 < R1 := by
  linarith

-- 16. Global Fano upper bound: for all asymmetry parameters q and detunings eps,
--     the Fano transmission profile never exceeds q^2 + 1
theorem fano_profile_le_global_peak (q eps : ℝ) :
    fanoProfile q eps ≤ q ^ 2 + 1 := by
  unfold fanoProfile
  have hden : 0 < 1 + eps ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have hdiff : 0 ≤ (q ^ 2 + 1) * (1 + eps ^ 2) - (q + eps) ^ 2 := by
    calc (q ^ 2 + 1) * (1 + eps ^ 2) - (q + eps) ^ 2
        = (1 - q * eps) ^ 2 := by ring
      _ ≥ 0 := sq_nonneg _
  linarith

-- 17. Canonical C26(D3h) EP1 threshold (kappa_EP1 = 0.330058 MHz): Hermitian splitting equals
--     0.660116 MHz at gamma = 0 and coalesces to 0 at gamma = 0.330058 MHz
theorem c26_d3h_ep1_frequency_bounds :
    ptEigenDiff 0.330058 0 = 0.660116 ∧ ptEigenDiff 0.330058 0.330058 = 0 := by
  constructor
  · rw [pt_hermitian_splitting_exact 0.330058 (by norm_num)]
    norm_num
  · exact pt_exceptional_point_coalescence 0.330058

-- 18. GW echo comb base harmonics: the n = 0 harmonic vanishes and n = 1 equals the
--     fundamental echo comb frequency 1 / deltaT
theorem echo_comb_harmonic_zero_and_fundamental (deltaT : ℝ) :
    echoHarmonicFreq 0 deltaT = 0 ∧ echoHarmonicFreq 1 deltaT = echoCombFreq deltaT := by
  unfold echoHarmonicFreq
  constructor <;> simp

-- 19. Sign invariance of reflected GW energy fraction under near-horizon phase flip Rs |-> -Rs
theorem gw250114_reflectivity_symm_even (Rs : ℝ) :
    reflectedEnergyFraction (-Rs) = reflectedEnergyFraction Rs := by
  unfold reflectedEnergyFraction
  ring

-- 20. Joint canonical closure bridging C26(D3h) PT-symmetric EP1 coalescence, Fano peak/null
--     bounds, GW250114 near-horizon reflected energy (< 0.4%), and 9.88 Hz echo comb spacing
theorem pt_fano_gw250114_canonical_closure (q eps Rs : ℝ) (hRs : |Rs| < 0.059) :
    ptEigenDiff 0.330058 0.330058 = 0 ∧
      fanoProfile q (-q) = 0 ∧
      fanoProfile q eps ≤ q ^ 2 + 1 ∧
      reflectedEnergyFraction Rs < 0.004 ∧
      (9.87 : ℝ) < echoCombFreq 0.10124 ∧
      echoCombFreq 0.10124 < 9.89 := by
  refine ⟨pt_exceptional_point_coalescence 0.330058,
    (fano_anti_resonance_null q eps).2,
    fano_profile_le_global_peak q eps,
    (gw250114_reflected_energy_bound Rs hRs).2,
    gw250114_echo_comb_spacing.1,
    gw250114_echo_comb_spacing.2⟩

#print axioms pt_hermitian_splitting_exact
#print axioms pt_exceptional_point_coalescence
#print axioms pt_subcritical_splitting_pos
#print axioms fano_anti_resonance_null
#print axioms gw250114_reflected_energy_bound
#print axioms fano_asymmetry_hermitian_unit
#print axioms fano_asymmetry_ge_one
#print axioms fano_asymmetry_monotone_gamma
#print axioms gw_barrier_flux_conservation
#print axioms gw250114_echo_comb_spacing
#print axioms pt_broken_regime_im_splitting_pos
#print axioms pt_eigen_diff_scale
#print axioms fano_peak_at_reciprocal_q
#print axioms echo_comb_harmonic_spacing
#print axioms gw250114_reflectivity_antitone_flux
#print axioms fano_profile_le_global_peak
#print axioms c26_d3h_ep1_frequency_bounds
#print axioms echo_comb_harmonic_zero_and_fundamental
#print axioms gw250114_reflectivity_symm_even
#print axioms pt_fano_gw250114_canonical_closure

end UHFT.PTSymmetricFanoGW250114Echoes20
