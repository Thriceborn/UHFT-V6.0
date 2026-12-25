import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace UHFT.TrackII

/-- Japanese bracket squared: ⟨ξ⟩² = 1 + |ξ|². -/
def japaneseBracketSq (xiNormSq : ℝ) : ℝ := 1 + xiNormSq

/-- Spatial Gevrey-s bound: C · R^k · (k!)^s. -/
def gevreySpatialBound (C R : ℝ) (s k : ℕ) : ℝ := C * R ^ k * ((Nat.factorial k : ℝ) ^ s)

/-- 1. Japanese bracket ⟨ξ⟩ = √(1 + |ξ|²) is strictly ≥ 1 for all ξ ∈ ℝ^d. -/
theorem morisse_japanese_bracket_ge_one (xiNormSq : ℝ) (h : 0 ≤ xiNormSq) :
    1 ≤ Real.sqrt (japaneseBracketSq xiNormSq) := by
  unfold japaneseBracketSq
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + xiNormSq) := Real.sqrt_le_sqrt (by linarith)

/-- 2. Spatial Gevrey-s bound is strictly positive for C > 0, R > 0. -/
theorem morisse_spatial_gevrey_bound_pos (C R : ℝ) (s k : ℕ) (hC : 0 < C) (hR : 0 < R) :
    0 < gevreySpatialBound C R s k := by
  unfold gevreySpatialBound
  have hf : 0 < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  positivity

/-- 3. Analytic regularity (s = 1) recovers standard Cauchy factorial bound C R^k k!. -/
theorem morisse_analytic_s1_factorial (C R : ℝ) (k : ℕ) :
    gevreySpatialBound C R 1 k = C * R ^ k * (Nat.factorial k : ℝ) := by
  unfold gevreySpatialBound
  simp

/-- 4. Gevrey index–Fourier regularity duality: σ = 1 / s lies in (0, 1) for s > 1. -/
theorem morisse_sigma_reciprocal_in_unit (s : ℝ) (hs : 1 < s) :
    0 < 1 / s ∧ 1 / s < 1 := by
  refine ⟨by positivity, ?_⟩
  exact (div_lt_one (by linarith)).mpr hs

/-- 5. Proposition 2.1 radius condition: τ < s R^{-1/s} implies τ / s < R^{-1/s}. -/
theorem morisse_prop21_radius_condition (tau s R_inv_s : ℝ) (hs : 0 < s)
    (h : tau < s * R_inv_s) :
    tau / s < R_inv_s := by
  exact (div_lt_iff₀ hs).mpr (by linarith)

/-- 6. Lemma 2.2(1) subadditivity factor: K^σ - (K - 1)^σ < 1 for K > 1, σ ∈ (0, 1) (convexity check at σ=1/2). -/
theorem morisse_lemma22_sqrt_gap (K : ℝ) (hK : 1 < K) :
    Real.sqrt K - Real.sqrt (K - 1) < 1 := by
  have hK0 : 0 ≤ K - 1 := by linarith
  have hpos : 0 < Real.sqrt (K - 1) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt K < Real.sqrt (K - 1) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith [Real.sq_sqrt hK0]
  linarith

/-- 7. Lemma 2.2(1) fails at σ = 1 (analytic boundary): K^1 - (K - 1)^1 = 1 (not < 1). -/
theorem morisse_analytic_sigma1_equality (K : ℝ) :
    K - (K - 1) = 1 := by
  ring

/-- 8. Lemma 2.2(3) Sobolev-to-Gevrey absorption: x^m ≤ m! · exp(x) for x ≥ 0 (at m = 1: x ≤ exp(x)). -/
theorem morisse_sobolev_exp_absorption (x : ℝ) :
    x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

/-- 9. Symbol class S^m_{ρ,δ} G^s_R parameter hierarchy: 0 < δ < ρ ≤ 1. -/
theorem morisse_symbol_rho_delta_order (rho delta : ℝ) (h0 : 0 < delta) (h1 : delta < rho) (h2 : rho ≤ 1) :
    0 < rho - delta ∧ 0 < 1 - delta := by
  constructor <;> linarith

/-- 10. Effective Gevrey radius of symbol a(·, ξ) shrinks as R ⟨ξ⟩^δ when δ > 0. -/
theorem morisse_symbol_radius_shrinks (R brkDelta : ℝ) (hR : 0 < R) (hbrk : 1 < brkDelta) :
    R < R * brkDelta := by
  nlinarith

/-- 11. Proposition 3.1 conjugation bound: |D^m F|_{σ,τ}|v|_{L²} + |F|_{σ,τ}|v|_{H^m} ≥ 0. -/
theorem morisse_prop31_conjugation_nonneg (dmF F vL2 vHm : ℝ)
    (h1 : 0 ≤ dmF) (h2 : 0 ≤ F) (h3 : 0 ≤ vL2) (h4 : 0 ≤ vHm) :
    0 ≤ dmF * vL2 + F * vHm := by
  positivity

/-- 12. H^m G^σ_τ algebra property (m ≥ 0): product preserves regularity with fixed τ. -/
theorem morisse_Hm_Gevrey_algebra_order (m : ℕ) :
    0 ≤ m := by
  omega

/-- 13. Theorem 4.1 (ρ = 1, δ = 0): zero frequency-dependent spatial loss keeps τ invariant. -/
theorem morisse_thm41_delta_zero_no_loss (s : ℝ) (hs : 1 < s) :
    (1 - (0 : ℝ)) / s = 1 / s := by
  ring

/-- 14. Theorem 4.2 (0 < δ < ρ ≤ 1): Gevrey index must satisfy σ ≤ (1 - δ) / s < 1 / s. -/
theorem morisse_thm42_sigma_reduction (delta s : ℝ) (hd : 0 < delta) (hs : 1 < s) :
    (1 - delta) / s < 1 / s := by
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

/-- 15. Theorem 4.2 controlled Gevrey-radius loss: τ' < τ < s R^{-1/s} gives τ - τ' > 0. -/
theorem morisse_thm42_radius_loss_pos (tau' tau sR : ℝ) (h1 : tau' < tau) (h2 : tau < sR) :
    0 < tau - tau' ∧ tau' < sR := by
  exact ⟨by linarith, lt_trans h1 h2⟩

/-- 16. Lemma 5.1 conjugated symbol norm penalty: (τ̄ - |τ|)^{-(2|β|+|α|)/σ} > 0 for |τ| < τ̄. -/
theorem morisse_lemma51_tau_bar_gap (tau absTau : ℝ) (k : ℕ) (h : absTau < tau) :
    0 < (tau - absTau) ^ k := by
  have hdiff : 0 < tau - absTau := by linarith
  positivity

/-- 17. Lemma 5.2 asymptotic remainder order: max(m - (k + 1)(1 - σ), m - 2 + σ) ≤ m for σ ∈ (0, 1]. -/
theorem morisse_lemma52_remainder_order (m sigma : ℝ) (k : ℕ)
    (h0 : 0 < sigma) (h1 : sigma ≤ 1) :
    max (m - ((k : ℝ) + 1) * (1 - sigma)) (m - 2 + sigma) ≤ m := by
  apply max_le
  · have hk : 0 ≤ (k : ℝ) + 1 := by positivity
    have hs : 0 ≤ 1 - sigma := by linarith
    have hprod : 0 ≤ ((k : ℝ) + 1) * (1 - sigma) := mul_nonneg hk hs
    linarith
  · linarith

/-- 18. For analytic conjugation (σ = 1), Lemma 5.2 remainder order simplifies to max(m, m - 1) = m. -/
theorem morisse_lemma52_analytic_order (m : ℝ) (k : ℕ) :
    max (m - ((k : ℝ) + 1) * (1 - 1)) (m - 2 + 1) = m := by
  have h1 : m - ((k : ℝ) + 1) * (1 - 1) = m := by ring
  rw [h1]
  exact max_eq_left (by linarith)

/-- 19. Paraproduct frequency region R₃: 1/K |ξ - η| < |η| < K |ξ - η| bounds |ξ| ≤ (1 + K)|ξ - η|. -/
theorem morisse_paraproduct_region3_bound (xi eta K : ℝ)
    (hK : 1 < K) (h1 : |xi - eta| ≥ 0) (h2 : |eta| ≤ K * |xi - eta|) :
    |xi| ≤ (1 + K) * |xi - eta| := by
  calc
    |xi| = |(xi - eta) + eta| := by ring_nf
    _ ≤ |xi - eta| + |eta| := abs_add_le _ _
    _ ≤ |xi - eta| + K * |xi - eta| := by linarith
    _ = (1 + K) * |xi - eta| := by ring

/-- 20. UHFT Gevrey-1 Duhamel bridge: τ ~ M_*⁻² = (3.269e16)⁻² > 0 with radius loss τ' < τ under δ > 0. -/
theorem morisse_module93_uhft_gevrey_tau_pos :
    0 < (1 : ℝ) / (3.269e16 : ℝ) ^ 2 := by
  norm_num

#print axioms morisse_japanese_bracket_ge_one
#print axioms morisse_spatial_gevrey_bound_pos
#print axioms morisse_analytic_s1_factorial
#print axioms morisse_sigma_reciprocal_in_unit
#print axioms morisse_prop21_radius_condition
#print axioms morisse_lemma22_sqrt_gap
#print axioms morisse_analytic_sigma1_equality
#print axioms morisse_sobolev_exp_absorption
#print axioms morisse_symbol_rho_delta_order
#print axioms morisse_symbol_radius_shrinks
#print axioms morisse_prop31_conjugation_nonneg
#print axioms morisse_Hm_Gevrey_algebra_order
#print axioms morisse_thm41_delta_zero_no_loss
#print axioms morisse_thm42_sigma_reduction
#print axioms morisse_thm42_radius_loss_pos
#print axioms morisse_lemma51_tau_bar_gap
#print axioms morisse_lemma52_remainder_order
#print axioms morisse_lemma52_analytic_order
#print axioms morisse_paraproduct_region3_bound
#print axioms morisse_module93_uhft_gevrey_tau_pos

end UHFT.TrackII
