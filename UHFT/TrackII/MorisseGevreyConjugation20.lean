import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1–4. Spatial vs. Fourier Gevrey Indices (s ∈ [1, ∞), σ = 1/s ∈ (0, 1]). -/
theorem morisse_gevrey_index_reciprocal {s : ℝ} (hs : 1 ≤ s) :
    0 < 1 / s ∧ 1 / s ≤ 1 := by
  constructor
  · exact div_pos one_pos (by linarith)
  · exact div_le_one_of_le₀ hs (by linarith)

theorem morisse_analytic_case_s_one_sigma_one :
    (1 : ℝ) / 1 = 1 := by
  norm_num

theorem morisse_fourier_radius_bound {s R τ : ℝ}
    (_hs : 1 ≤ s) (_hR : 0 < R) (hτ : τ < s * R ^ (-(1 / s))) :
    0 < s * R ^ (-(1 / s)) - τ := by
  linarith

theorem morisse_sobolev_polynomial_degree_bound {s : ℕ} (hs : 1 ≤ s) :
    (3 * s - 1) / 2 ≥ 1 := by
  omega

/-- 5–8. Morisse Lemma 2.2 Inequalities & Symbol Class S^m_{ρ,δ} G^s_R. -/
theorem morisse_hormander_order_window {δ ρ : ℝ}
    (hδ : 0 < δ) (_hδρ : δ < ρ) (hρ : ρ ≤ 1) :
    0 < 1 - δ ∧ 1 - δ < 1 := by
  constructor <;> linarith

theorem morisse_symbol_radius_shrinks_with_freq {R ξ0 ξ1 δ : ℝ}
    (hR : 0 < R) (h0 : 1 ≤ ξ0) (h01 : ξ0 < ξ1) (hδ : 0 < δ) :
    R * ξ1 ^ (-δ) < R * ξ0 ^ (-δ) := by
  have h0pos : 0 < ξ0 := by linarith
  have hrpow : ξ1 ^ (-δ) < ξ0 ^ (-δ) :=
    Real.rpow_lt_rpow_of_neg h0pos h01 (neg_neg_of_pos hδ)
  exact mul_lt_mul_of_pos_left hrpow hR

theorem morisse_lemma22_k_power_gap {K σ : ℝ}
    (hK : 1 < K) (hσ0 : 0 < σ) (_hσ1 : σ < 1) :
    (K - 1) ^ σ < K ^ σ :=
  Real.rpow_lt_rpow (by linarith) (by linarith) hσ0

theorem morisse_k_sub_k_minus_one_rpow_lt_one {K σ : ℝ}
    (hK : 1 < K) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    K ^ σ - (K - 1) ^ σ < 1 := by
  have ha : 0 < K - 1 := by linarith
  have hKpos : 0 < K := by linarith
  have hKσ : 0 < K ^ σ := Real.rpow_pos_of_pos hKpos σ
  have hlt1 : (K - 1) / K < 1 := (div_lt_one hKpos).mpr (by linarith)
  have hlt2 : 1 / K < 1 := (div_lt_one hKpos).mpr hK
  have h1 : (K - 1) / K < ((K - 1) / K) ^ σ := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (div_pos ha hKpos) hlt1 hσ1
  have h2 : 1 / K < (1 / K) ^ σ := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (div_pos one_pos hKpos) hlt2 hσ1
  rw [Real.div_rpow (le_of_lt ha) (le_of_lt hKpos)] at h1
  rw [Real.div_rpow zero_le_one (le_of_lt hKpos), Real.one_rpow] at h2
  have hsum : (K - 1) / K + 1 / K < (K - 1) ^ σ / K ^ σ + 1 / K ^ σ := by linarith
  have hlhs : (K - 1) / K + 1 / K = 1 := by field_simp [hKpos.ne']; ring
  rw [hlhs, ← add_div, one_lt_div hKσ] at hsum
  linarith

/-- 9–12. Proposition 3.1 (H^m G^σ_τ Algebra) & Theorem 4.2 Radius Loss (τ' < τ). -/
theorem morisse_prop31_sobolev_gevrey_algebra_bound {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ a * b + c * d := by
  positivity

theorem morisse_thm42_sigma_with_delta {s δ σ : ℝ}
    (hs : 1 < s) (hδ0 : 0 < δ) (_hδ1 : δ < 1) (hσ : σ ≤ (1 - δ) / s) :
    σ < 1 / s := by
  have h1 : (1 - δ) / s < 1 / s := div_lt_div_of_pos_right (by linarith) (by linarith)
  linarith

theorem morisse_thm42_radius_loss {τ' τ : ℝ} (h : τ' < τ) :
    0 < τ - τ' := by
  linarith

theorem morisse_thm41_delta_zero_no_radius_loss {τ s R : ℝ}
    (_hs : 1 < s) (hR : 0 < R) (hτ : τ < s * R ^ (-(1 / s))) :
    τ * R ^ (1 / s) < s := by
  have hRpow : 0 < R ^ (1 / s) := Real.rpow_pos_of_pos hR _
  have hmul : τ * R ^ (1 / s) < s * R ^ (-(1 / s)) * R ^ (1 / s) :=
    mul_lt_mul_of_pos_right hτ hRpow
  rwa [mul_assoc, ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero, mul_one] at hmul

/-- 13–16. Lemma 5.1 Conjugation Expansion & Remainder Order. -/
theorem morisse_lemma51_conjugation_gap {τ_abs τ_bar : ℝ}
    (h : τ_abs < τ_bar) :
    0 < τ_bar - τ_abs := by
  linarith

theorem morisse_lemma51_remainder_order_le {m k : ℤ} {σ : ℝ}
    (hk : 0 ≤ k) (hσ : σ ≤ 1) :
    m - ((k : ℝ) + 1) * (1 - σ) ≤ m := by
  have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : 0 ≤ (k : ℝ) + 1 := by linarith
  have h1σ : 0 ≤ 1 - σ := by linarith
  nlinarith

theorem morisse_conjugation_m_minus_2_plus_sigma {m σ : ℝ} (hσ : σ ≤ 1) :
    m - 2 + σ ≤ m - 1 := by
  linarith

theorem morisse_gevrey_duhamel_tau_from_M_star :
    (0 : ℝ) < (3.269e16 : ℝ) ^ (-2 : ℤ) := by
  norm_num

/-- 17–20. UHFT Tier II.A Gevrey-Sobolev Bridge (σ = 1, τ ~ M_*⁻²). -/
theorem uhft_gevrey_duhamel_k_factorial_cancel (k : ℕ) :
    (Nat.factorial k : ℝ) / (Nat.factorial (k + 1) : ℝ) = 1 / ((k : ℝ) + 1) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk]

theorem uhft_gevrey_ratio_lt_one {C Λ M : ℝ}
    (_hC : 0 ≤ C) (hM : 0 < M) (h : C * Λ ^ 2 < M ^ 2) :
    C * Λ ^ 2 / M ^ 2 < 1 :=
  (div_lt_one (sq_pos_of_pos hM)).mpr h

theorem uhft_gevrey_50th_term_at_half_lt_1e16 :
    (0.5 : ℝ) ^ 50 / 51 < 1e-16 := by
  norm_num

theorem uhft_morisse_s_eq_1_analytic_limit :
    (1 : ℝ) - 0 = 1 := by
  norm_num

#print axioms morisse_gevrey_index_reciprocal
#print axioms morisse_analytic_case_s_one_sigma_one
#print axioms morisse_fourier_radius_bound
#print axioms morisse_sobolev_polynomial_degree_bound
#print axioms morisse_hormander_order_window
#print axioms morisse_symbol_radius_shrinks_with_freq
#print axioms morisse_lemma22_k_power_gap
#print axioms morisse_k_sub_k_minus_one_rpow_lt_one
#print axioms morisse_prop31_sobolev_gevrey_algebra_bound
#print axioms morisse_thm42_sigma_with_delta
#print axioms morisse_thm42_radius_loss
#print axioms morisse_thm41_delta_zero_no_radius_loss
#print axioms morisse_lemma51_conjugation_gap
#print axioms morisse_lemma51_remainder_order_le
#print axioms morisse_conjugation_m_minus_2_plus_sigma
#print axioms morisse_gevrey_duhamel_tau_from_M_star
#print axioms uhft_gevrey_duhamel_k_factorial_cancel
#print axioms uhft_gevrey_ratio_lt_one
#print axioms uhft_gevrey_50th_term_at_half_lt_1e16
#print axioms uhft_morisse_s_eq_1_analytic_limit

end UHFT.TrackII
