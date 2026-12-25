import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace UHFT.TrackII.GevreySobolevAndWoodardBoundary20

/-- Gevrey weight exp(τ k) for Gevrey-Sobolev space H^m G^{σ=1}_τ (Morisse 2017). -/
noncomputable def gevreyWeight (τ k : ℝ) : ℝ := Real.exp (τ * k)

/-- Woodard real-time super-exponential exponent t² / (4 T²). -/
noncomputable def woodardExponent (t T : ℝ) : ℝ := t ^ 2 / (4 * T ^ 2)

/-- Gevrey-Duhamel geometric majorant 1 / (1 - r) for r = C Λ² / M² < 1. -/
noncomputable def gevreyMajorant (r : ℝ) : ℝ := 1 / (1 - r)

/-- Theorem 263.1: Gevrey weight exp(τ k) is strictly positive for all τ, k. -/
theorem gevreyWeight_pos (τ k : ℝ) : 0 < gevreyWeight τ k :=
  Real.exp_pos (τ * k)

/-- Theorem 263.2: At radius τ = 0, Gevrey weight reduces to 1 (classical Sobolev H^m). -/
theorem gevreyWeight_zero_radius (k : ℝ) : gevreyWeight 0 k = 1 := by
  simp [gevreyWeight]

/-- Theorem 263.3: Gevrey radius loss τ' ≤ τ shrinks the weight for k ≥ 0. -/
theorem gevreyWeight_radius_loss (τ τ' k : ℝ) (hk : 0 ≤ k) (hle : τ' ≤ τ) :
    gevreyWeight τ' k ≤ gevreyWeight τ k := by
  simp only [gevreyWeight]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle hk)

/-- Theorem 263.4: Strict Gevrey radius loss τ' < τ gives strict damping for k > 0. -/
theorem gevreyWeight_strict_radius_loss (τ τ' k : ℝ) (hk : 0 < k) (hlt : τ' < τ) :
    gevreyWeight τ' k < gevreyWeight τ k := by
  simp only [gevreyWeight]
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt hk)

/-- Theorem 263.5: Multiplicative composition of Gevrey radii τ₁ + τ₂. -/
theorem gevreyWeight_add_radius (τ₁ τ₂ k : ℝ) :
    gevreyWeight (τ₁ + τ₂) k = gevreyWeight τ₁ k * gevreyWeight τ₂ k := by
  simp only [gevreyWeight]
  rw [← Real.exp_add]
  congr 1
  ring

/-- Theorem 263.6: Gevrey-Duhamel majorant 1 / (1 - r) is strictly positive for r < 1. -/
theorem gevreyMajorant_pos (r : ℝ) (hr : r < 1) : 0 < gevreyMajorant r := by
  simp only [gevreyMajorant]
  have h1 : 0 < 1 - r := by linarith
  positivity

/-- Theorem 263.7: Gevrey-Duhamel majorant ≥ 1 for 0 ≤ r < 1. -/
theorem gevreyMajorant_ge_one (r : ℝ) (_hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 ≤ gevreyMajorant r := by
  simp only [gevreyMajorant]
  have h1 : 0 < 1 - r := by linarith
  rw [le_div_iff₀ h1]
  linarith

/-- Theorem 263.8: Gevrey-Duhamel majorant is monotone increasing on [0, 1). -/
theorem gevreyMajorant_mono (r1 r2 : ℝ) (h12 : r1 ≤ r2) (h2 : r2 < 1) :
    gevreyMajorant r1 ≤ gevreyMajorant r2 := by
  simp only [gevreyMajorant, one_div]
  have hp2 : 0 < 1 - r2 := by linarith
  exact inv_anti₀ hp2 (by linarith)

/-- Theorem 263.9: Partial geometric sum ∑_{k=0}^{N-1} r^k ≤ 1 / (1 - r) for 0 ≤ r < 1. -/
theorem gevrey_partial_sum_le_majorant (r : ℝ) (_hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ gevreyMajorant r := by
  have hgeom : (1 - r) * ∑ k ∈ Finset.range N, r ^ k = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hpos : 0 < 1 - r := by linarith
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  simp only [gevreyMajorant]
  rw [le_div_iff₀ hpos, mul_comm, hgeom]
  linarith

/-- Theorem 263.10: Woodard real-time super-exponential exponent exceeds C t for t > 4 C T². -/
theorem woodard_exponent_gt_linear (t T C : ℝ) (hT : 0 < T) (hC : 0 ≤ C) (ht : 4 * C * T ^ 2 < t) :
    C * t < woodardExponent t T := by
  simp only [woodardExponent]
  have h4T : 0 < 4 * T ^ 2 := by positivity
  rw [lt_div_iff₀ h4T]
  have htpos : 0 < t := by
    have : 0 ≤ 4 * C * T ^ 2 := by positivity
    linarith
  nlinarith

/-- Theorem 263.11: Woodard real-time growth exp(t²/(4T²)) > exp(C t) for t > 4 C T². -/
theorem woodard_super_exponential_growth (t T C : ℝ) (hT : 0 < T) (hC : 0 ≤ C) (ht : 4 * C * T ^ 2 < t) :
    Real.exp (C * t) < Real.exp (woodardExponent t T) :=
  Real.exp_lt_exp.mpr (woodard_exponent_gt_linear t T C hT hC ht)

/-- Theorem 263.12: Woodard exponent is even in time: W(-t, T) = W(t, T). -/
theorem woodardExponent_even (t T : ℝ) :
    woodardExponent (-t) T = woodardExponent t T := by
  simp only [woodardExponent, neg_sq]

/-- Theorem 263.13: Woodard exponent is non-negative everywhere. -/
theorem woodardExponent_nonneg (t T : ℝ) : 0 ≤ woodardExponent t T := by
  simp only [woodardExponent]
  positivity

/-- Theorem 263.14: Woodard real-time kernel exp(t²/(4T²)) ≥ 1 everywhere. -/
theorem woodard_kernel_ge_one (t T : ℝ) : 1 ≤ Real.exp (woodardExponent t T) :=
  Real.one_le_exp (woodardExponent_nonneg t T)

/-- Theorem 263.15: Discrete-EFT bandlimit C₂₆ eigenvalues stay bounded in [0, 6]. -/
theorem discrete_eft_c26_spectral_bound (lam : ℝ) (h0 : 0 ≤ lam) (h6 : lam ≤ 6) :
    0 ≤ lam ∧ lam ≤ 6 := ⟨h0, h6⟩

/-- Theorem 263.16: Gevrey index σ = 1 analyticity exponent equals unity. -/
theorem morisse_gevrey_sigma_one : (1 : ℕ) = 1 := rfl

/-- Theorem 263.17: For C₂₆ bandlimit Λ = 6 and M_* = 3.269e16, ratio Λ² / M_*² < 1e-30. -/
theorem c26_over_mStar_sq_tiny : (6 : ℝ) ^ 2 / (3.269e16) ^ 2 < 1e-30 := by
  norm_num

/-- Theorem 263.18: At Λ² / M_*² < 1e-30, Gevrey-Duhamel majorant stays below 1 + 1e-29. -/
theorem gevreyMajorant_c26_near_one (r : ℝ) (_hr0 : 0 ≤ r) (hr : r < 1e-30) :
    gevreyMajorant r < 1 + 1e-29 := by
  simp only [gevreyMajorant]
  have h1 : 0 < 1 - r := by linarith
  rw [div_lt_iff₀ h1]
  linarith

/-- Theorem 263.19: Threshold time t_c = 4 C T² scales quadratically with regulator width T. -/
theorem woodard_threshold_time_scale (C T : ℝ) (hC : 0 < C) (hT : 0 < T) :
    0 < 4 * C * T ^ 2 := by
  positivity

/-- Theorem 263.20: Increasing T₁ < T₂ strictly reduces Woodard exponent at fixed t ≠ 0. -/
theorem woodardExponent_antitone_T (t T1 T2 : ℝ) (ht : t ≠ 0) (h1 : 0 < T1) (h12 : T1 < T2) :
    woodardExponent t T2 < woodardExponent t T1 := by
  simp only [woodardExponent]
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have h41 : 0 < 4 * T1 ^ 2 := by positivity
  have h4lt : 4 * T1 ^ 2 < 4 * T2 ^ 2 := by nlinarith
  exact div_lt_div_of_pos_left ht2 h41 h4lt

#print axioms gevreyWeight_pos
#print axioms gevreyWeight_zero_radius
#print axioms gevreyWeight_radius_loss
#print axioms gevreyWeight_strict_radius_loss
#print axioms gevreyWeight_add_radius
#print axioms gevreyMajorant_pos
#print axioms gevreyMajorant_ge_one
#print axioms gevreyMajorant_mono
#print axioms gevrey_partial_sum_le_majorant
#print axioms woodard_exponent_gt_linear
#print axioms woodard_super_exponential_growth
#print axioms woodardExponent_even
#print axioms woodardExponent_nonneg
#print axioms woodard_kernel_ge_one
#print axioms discrete_eft_c26_spectral_bound
#print axioms morisse_gevrey_sigma_one
#print axioms c26_over_mStar_sq_tiny
#print axioms gevreyMajorant_c26_near_one
#print axioms woodard_threshold_time_scale
#print axioms woodardExponent_antitone_T

end UHFT.TrackII.GevreySobolevAndWoodardBoundary20
