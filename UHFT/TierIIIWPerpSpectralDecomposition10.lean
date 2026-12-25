import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace UHFT.TierIIIWPerpSpectralDecomposition10

-- 1. Orthogonal decomposition of prolate template k_lam = alpha * v0 + w_perp
theorem prolate_template_orthogonal_norm_sq
    (k_norm_sq alpha w_perp_norm_sq v0_norm_sq inner_v0_w : ℝ)
    (hv0 : v0_norm_sq = 1) (horth : inner_v0_w = 0)
    (h_pyth : k_norm_sq = alpha ^ 2 * v0_norm_sq + 2 * alpha * inner_v0_w + w_perp_norm_sq) :
    k_norm_sq = alpha ^ 2 + w_perp_norm_sq := by
  rw [hv0, horth] at h_pyth
  linarith

-- 2. Energy-form split: E_tpl = lam1 * alpha^2 + E_perp when v0 is an eigenvector of Q_L
theorem prolate_template_energy_split
    (E_tpl lam1 alpha E_perp cross_term : ℝ)
    (h_orth_Q : cross_term = 0)
    (h_split : E_tpl = lam1 * alpha ^ 2 + 2 * alpha * cross_term + E_perp) :
    E_tpl = lam1 * alpha ^ 2 + E_perp := by
  rw [h_orth_Q] at h_split
  linarith

-- 3. Q^(1/2) energy-norm bound on ||w_perp||^2 = 1 - alpha^2
theorem w_perp_energy_norm_upper_bound
    (E_tpl lam1 lam2 alpha w_perp_norm_sq E_perp : ℝ)
    (hgap : lam1 < lam2)
    (hnorm : 1 = alpha ^ 2 + w_perp_norm_sq)
    (hE : E_tpl = lam1 * alpha ^ 2 + E_perp)
    (hcoercive : lam2 * w_perp_norm_sq ≤ E_perp) :
    w_perp_norm_sq ≤ (E_tpl - lam1) / (lam2 - lam1) := by
  have hpos : 0 < lam2 - lam1 := sub_pos.mpr hgap
  rw [le_div_iff₀ hpos]
  have h_alpha : alpha ^ 2 = 1 - w_perp_norm_sq := by linarith
  have h_sub : E_tpl - lam1 = E_perp - lam1 * w_perp_norm_sq := by
    rw [hE, h_alpha]
    ring
  have h_bound : w_perp_norm_sq * (lam2 - lam1) = lam2 * w_perp_norm_sq - lam1 * w_perp_norm_sq := by
    ring
  linarith

-- 4. Fuchs-2 vs. Sonin-bulk split of w_perp: lambda_2 * ||w_2||^2 <= E_perp
theorem w_perp_fuchs2_bulk_energy_split
    (lam2 w2_norm_sq E_bulk E_perp : ℝ)
    (hbulk : 0 ≤ E_bulk)
    (hsplit : E_perp = lam2 * w2_norm_sq + E_bulk) :
    lam2 * w2_norm_sq ≤ E_perp := by
  linarith

-- 5. Quadratic suppression of bulk coupling in Q^(1/2) energy norm: c_bulk^2 < c_bulk for c_bulk in (0, 1)
theorem bulk_coupling_amplitude_vs_energy_square (c_bulk : ℝ)
    (hc0 : 0 < c_bulk) (hc1 : c_bulk < 1) :
    c_bulk ^ 2 < c_bulk := by
  nlinarith

-- 6. Naive L^2 Davis-Kahan blowup: when L^2 residual r exceeds spectral gap (lam2 - E_tpl) > 0, ratio > 1
theorem naive_l2_dk_blowup_when_res_exceeds_gap (r lam2 E_tpl : ℝ)
    (hgap : 0 < lam2 - E_tpl) (hblow : lam2 - E_tpl < r) :
    1 < r / (lam2 - E_tpl) := by
  exact (one_lt_div hgap).mpr hblow

-- 7. Coercive Q_L lower bound from Sonin bulk positivity c_sonin >= lam2
theorem coercive_q_lower_bound_from_sonin_positivity
    (lam2 c_sonin w2_sq w_bulk_sq E_perp : ℝ)
    (h_bulk_pos : 0 ≤ w_bulk_sq)
    (h_sonin : lam2 ≤ c_sonin)
    (h_split : E_perp = lam2 * w2_sq + c_sonin * w_bulk_sq) :
    lam2 * (w2_sq + w_bulk_sq) ≤ E_perp := by
  nlinarith

-- 8. Box-expansion monotonicity: expanding [-L/2, L/2] makes eps(L) monotonically non-increasing
theorem box_expansion_monotone_nonincreasing (eps : ℝ → ℝ)
    (h_anti : Antitone eps) {L1 L2 : ℝ} (hL : L1 ≤ L2) :
    eps L2 ≤ eps L1 :=
  h_anti hL

-- 9. Monotonicity leverage: any vanishing lower bound eps(L) >= -eta(L) -> 0 rules out negativity everywhere
theorem vanishing_lower_bound_implies_nonneg (eps : ℝ → ℝ) (L0 : ℝ)
    (h_anti : Antitone eps)
    (h_vanish : ∀ δ : ℝ, 0 < δ → ∃ L : ℝ, L0 ≤ L ∧ -δ ≤ eps L) :
    0 ≤ eps L0 := by
  by_contra h_neg
  push Not at h_neg
  have h_pos : 0 < -eps L0 := neg_pos.mpr h_neg
  rcases h_vanish (-eps L0 / 2) (by linarith) with ⟨L, hL0, h_lb⟩
  have h_le : eps L ≤ eps L0 := h_anti hL0
  linarith

-- 10. Canonical Module 164 closure
theorem tier3_w_perp_spectral_canonical_closure
    (eps : ℝ → ℝ) (L0 E_tpl lam1 lam2 alpha w_perp_norm_sq E_perp c_bulk : ℝ)
    (hgap : lam1 < lam2)
    (hnorm : 1 = alpha ^ 2 + w_perp_norm_sq)
    (hE : E_tpl = lam1 * alpha ^ 2 + E_perp)
    (hcoercive : lam2 * w_perp_norm_sq ≤ E_perp)
    (hc0 : 0 < c_bulk) (hc1 : c_bulk < 1)
    (h_anti : Antitone eps)
    (h_vanish : ∀ δ : ℝ, 0 < δ → ∃ L : ℝ, L0 ≤ L ∧ -δ ≤ eps L) :
    w_perp_norm_sq ≤ (E_tpl - lam1) / (lam2 - lam1) ∧
    c_bulk ^ 2 < c_bulk ∧
    0 ≤ eps L0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact w_perp_energy_norm_upper_bound E_tpl lam1 lam2 alpha w_perp_norm_sq E_perp hgap hnorm hE hcoercive
  · exact bulk_coupling_amplitude_vs_energy_square c_bulk hc0 hc1
  · exact vanishing_lower_bound_implies_nonneg eps L0 h_anti h_vanish

end UHFT.TierIIIWPerpSpectralDecomposition10

#print axioms UHFT.TierIIIWPerpSpectralDecomposition10.prolate_template_orthogonal_norm_sq
#print axioms UHFT.TierIIIWPerpSpectralDecomposition10.prolate_template_energy_split
#print axioms UHFT.TierIIIWPerpSpectralDecomposition10.w_perp_energy_norm_upper_bound
#print axioms UHFT.TierIIIWPerpSpectralDecomposition10.w_perp_fuchs2_bulk_energy_split
#print axioms UHFT.TierIIIWPerpSpectralDecomposition10.bulk_coupling_amplitude_vs_energy_square
#print axioms UHFT.TierIIIWPerpSpectralDecomposition10.naive_l2_dk_blowup_when_res_exceeds_gap
#print axioms UHFT.TierIIIWPerpSpectralDecomposition10.coercive_q_lower_bound_from_sonin_positivity
#print axioms UHFT.TierIIIWPerpSpectralDecomposition10.box_expansion_monotone_nonincreasing
#print axioms UHFT.TierIIIWPerpSpectralDecomposition10.vanishing_lower_bound_implies_nonneg
#print axioms UHFT.TierIIIWPerpSpectralDecomposition10.tier3_w_perp_spectral_canonical_closure
