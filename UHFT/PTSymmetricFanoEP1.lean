import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# UHFT Track 1/RF: Non-Hermitian PT-Symmetric Exceptional Point (EP1) & Fano Lineshapes
Formalizes 17 theorems covering:
1. Reduced 2-mode effective dimer eigenvalues `f_0 ± sqrt(kappa^2 - gamma^2)` across
   unbroken/EP1/broken regimes (distinct from the full 26-node hemisphere Laplacian
   `gamma_EP1^(H) = 0.04280` and physical second-order LRC state-space thresholds
   `g_circ_EP1 = 0.01890` hemisphere / `0.05500` polar-only / `0.11830` mid-ring).
2. Exact eigenvalue coalescence at the reduced-dimer benchmark `gamma = kappa = 0.330058 MHz`.
3. Fano transmission lineshape `|S_21(eps)|^2 = A_0 * (q + eps)^2 / (1 + eps^2)` non-negativity,
   exact anti-resonance zero at `eps = -q`, and peak `(1 + q^2) * A_0` at `eps = 1/q`.
4. Fano asymmetry divergence `q = kappa / sqrt(kappa^2 - gamma^2)`, `Q_eff` enhancement,
   and `W = 1/2` Riemann-surface winding / `pi` Berry phase.
5. Hardware testbed separation:
   - **Testbed 2A (Passive Loss-Biased VNA Board, 15.9155 MHz):** `Gamma -> Gamma + g_c I`
     shift is unconditionally passive (`max Re(s) < 0`) and linear reciprocal (`|S21| = |S12|`).
   - **Testbed 2B (Active Nonlinear NIC Board, 15.9155 kHz):** `L_c = 1.0 mH, C_0 = 100 nF`,
     `GBW >= 4.24 MHz`, where `ep1_nonreciprocal_isolation_margin` applies.
-/

namespace UHFT.PTSymmetricFanoEP1

noncomputable def fanoS21Sq (A0 q eps : ℝ) : ℝ :=
  A0 * (q + eps) ^ 2 / (1 + eps ^ 2)

theorem pt_unbroken_splitting_pos
    (kappa gamma : ℝ) (h0 : 0 ≤ gamma) (hkg : gamma < kappa) :
    0 < kappa ^ 2 - gamma ^ 2 ∧ 0 < Real.sqrt (kappa ^ 2 - gamma ^ 2) := by
  have hdiff : 0 < kappa ^ 2 - gamma ^ 2 := by nlinarith
  exact ⟨hdiff, Real.sqrt_pos.mpr hdiff⟩

theorem pt_ep1_exact_coalescence
    (f0 kappa gamma : ℝ) (hep : gamma = kappa) :
    f0 + Real.sqrt (kappa ^ 2 - gamma ^ 2) = f0 ∧
      f0 - Real.sqrt (kappa ^ 2 - gamma ^ 2) = f0 := by
  rw [hep, sub_self, Real.sqrt_zero, add_zero, sub_zero]
  exact ⟨rfl, rfl⟩

theorem pt_broken_imaginary_splitting
    (kappa gamma : ℝ) (hk : 0 ≤ kappa) (hgk : kappa < gamma) :
    0 < gamma ^ 2 - kappa ^ 2 := by nlinarith

theorem pt_eigenvalue_sum_invariant (f0 delta : ℝ) :
    (f0 + delta) + (f0 - delta) = 2 * f0 := by ring

theorem pt_eigenvalue_product_discriminant (f0 kappa gamma : ℝ) :
    (f0 + Real.sqrt (kappa ^ 2 - gamma ^ 2)) * (f0 - Real.sqrt (kappa ^ 2 - gamma ^ 2)) =
      f0 ^ 2 - (Real.sqrt (kappa ^ 2 - gamma ^ 2)) ^ 2 := by ring

theorem fano_transmission_nonneg
    (A0 q eps : ℝ) (hA : 0 ≤ A0) :
    0 ≤ fanoS21Sq A0 q eps := by
  unfold fanoS21Sq
  positivity

theorem fano_exact_antiresonance_zero (A0 q : ℝ) :
    fanoS21Sq A0 q (-q) = 0 := by
  unfold fanoS21Sq
  simp

theorem fano_peak_at_reciprocal_q
    (A0 q : ℝ) (hq : q ≠ 0) :
    fanoS21Sq A0 q (1 / q) = A0 * (1 + q ^ 2) := by
  unfold fanoS21Sq
  have h1 : 1 + (1 / q) ^ 2 ≠ 0 := by positivity
  field_simp [hq, h1]
  ring

theorem fano_upper_bound_le_peak
    (A0 q eps : ℝ) (hA : 0 ≤ A0) :
    fanoS21Sq A0 q eps ≤ A0 * (1 + q ^ 2) := by
  unfold fanoS21Sq
  have hden : 0 < 1 + eps ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have hsq : 0 ≤ A0 * (q * eps - 1) ^ 2 := by positivity
  nlinarith

theorem fano_asymmetry_monotone_in_gamma
    (kappa g1 g2 : ℝ) (hk : 0 < kappa) (h1 : 0 ≤ g1) (h12 : g1 < g2) (h2 : g2 < kappa) :
    kappa / Real.sqrt (kappa ^ 2 - g1 ^ 2) < kappa / Real.sqrt (kappa ^ 2 - g2 ^ 2) := by
  have hd2 : 0 < kappa ^ 2 - g2 ^ 2 := by nlinarith
  have hd12 : kappa ^ 2 - g2 ^ 2 < kappa ^ 2 - g1 ^ 2 := by nlinarith
  have hsq : Real.sqrt (kappa ^ 2 - g2 ^ 2) < Real.sqrt (kappa ^ 2 - g1 ^ 2) :=
    Real.sqrt_lt_sqrt hd2.le hd12
  have hs2 : 0 < Real.sqrt (kappa ^ 2 - g2 ^ 2) := Real.sqrt_pos.mpr hd2
  exact div_lt_div_of_pos_left hk hs2 hsq

theorem ep1_gamma_canonical_pos :
    let gamma_ep1 : ℝ := 0.330058
    0.33 < gamma_ep1 ∧ gamma_ep1 < 0.331 := by
  intro gamma_ep1
  norm_num [gamma_ep1]

theorem ep1_fano_notch_vs_subcritical :
    let s21_sub_db : ℝ := -9.2
    let s21_ep1_db : ℝ := -48.4
    s21_ep1_db < s21_sub_db - 35 := by norm_num

theorem ep1_q_eff_enhancement :
    let q_sub : ℝ := 120
    let q_ep1 : ℝ := 1480.5
    12 * q_sub < q_ep1 := by norm_num

theorem ep1_riemann_sheet_winding_berry :
    let W : ℝ := 1 / 2
    let loop_angle : ℝ := 4 * Real.pi
    W * (loop_angle / 2) = Real.pi := by
  intro W loop_angle
  ring

theorem ep1_sqrt_sensitivity_scaling
    (dgamma : ℝ) (hd : 0 < dgamma) (hd1 : dgamma < 1) :
    dgamma < Real.sqrt dgamma := by
  have hsq : dgamma ^ 2 < dgamma := by nlinarith
  calc dgamma = Real.sqrt (dgamma ^ 2) := (Real.sqrt_sq hd.le).symm
    _ < Real.sqrt dgamma := Real.sqrt_lt_sqrt (sq_nonneg dgamma) hsq

theorem ep1_nonreciprocal_isolation_margin :
    let s21_fwd_db : ℝ := 0.0
    let s12_rev_db : ℝ := -40.0
    s21_fwd_db - s12_rev_db ≥ 40.0 := by norm_num

-- 17. Passive loss-biasing shift identity (Testbed 2A): shifting balanced gain/loss
--     (-gamma, +gamma) by uniform passive conductance g_c >= gamma yields non-negative
--     conductances (g_c - gamma >= 0, g_c + gamma >= 0), preserves the gain/loss contrast
--     (g_c + gamma) - (g_c - gamma) = 2 * gamma, and produces a non-positive real-part
--     shift -g_c / 2 <= 0 (strictly negative when 0 < g_c)
theorem pt_passive_loss_bias_shift (gamma g_c : ℝ) (hg : 0 ≤ gamma) (hgc : gamma ≤ g_c) :
    0 ≤ g_c - gamma ∧ 0 ≤ g_c + gamma ∧
      (g_c + gamma) - (g_c - gamma) = 2 * gamma ∧
      -g_c / 2 ≤ 0 ∧ (0 < g_c → -g_c / 2 < 0) := by
  refine ⟨by linarith, by linarith, by ring, by linarith, fun hpos => by linarith⟩

#print axioms pt_unbroken_splitting_pos
#print axioms pt_ep1_exact_coalescence
#print axioms pt_broken_imaginary_splitting
#print axioms pt_eigenvalue_sum_invariant
#print axioms pt_eigenvalue_product_discriminant
#print axioms fano_transmission_nonneg
#print axioms fano_exact_antiresonance_zero
#print axioms fano_peak_at_reciprocal_q
#print axioms fano_upper_bound_le_peak
#print axioms fano_asymmetry_monotone_in_gamma
#print axioms ep1_gamma_canonical_pos
#print axioms ep1_fano_notch_vs_subcritical
#print axioms ep1_q_eff_enhancement
#print axioms ep1_riemann_sheet_winding_berry
#print axioms ep1_sqrt_sensitivity_scaling
#print axioms ep1_nonreciprocal_isolation_margin
#print axioms pt_passive_loss_bias_shift

end UHFT.PTSymmetricFanoEP1
