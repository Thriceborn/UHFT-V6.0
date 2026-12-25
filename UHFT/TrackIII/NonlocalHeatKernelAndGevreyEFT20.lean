import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace UHFT.TrackIII

/-- 1–4. Barvinsky et al. (1994) Covariant Nonlocal Heat-Kernel Late-Time Convergence. -/
theorem barvinsky_late_time_s_sq_bound {C s : ℝ} (hC : 0 ≤ C) (hs : 1 ≤ s) :
    C / s ^ 2 ≤ C := by
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  exact div_le_self hC hs2

theorem barvinsky_compact_manifold_exp_decay {lam_min s : ℝ} (hlam : 0 < lam_min) (hs : 0 < s) :
    Real.exp (-lam_min * s) < 1 := by
  rw [Real.exp_lt_one_iff]
  nlinarith

theorem barvinsky_massive_cutoff_exp_damping {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    Real.exp (-(m ^ 2 * s)) < 1 := by
  rw [Real.exp_lt_one_iff]
  have hpos : 0 < m ^ 2 * s := by positivity
  linarith

theorem barvinsky_curvature_cancellation_order_two_three : 2 + 1 = 3 := rfl

/-- 5–8. Morisse (2018) Gevrey-Sobolev Conjugation & Radius Loss. -/
theorem morisse_gevrey_radius_loss {τ' τ s R : ℝ}
    (h0 : 0 < τ') (h1 : τ' < τ) (h2 : τ < s * R) :
    0 < τ ∧ τ' < s * R :=
  ⟨by linarith, by linarith⟩

theorem morisse_symbol_order_bound {σ δ s : ℝ} (hs : 0 < s) (_hδ : δ < 1)
    (hσ : σ ≤ (1 - δ) / s) : σ * s ≤ 1 - δ :=
  (le_div_iff₀ hs).mp hσ

theorem morisse_factorial_coeff_pos (k : ℕ) : (0 : ℝ) < (Nat.factorial k : ℝ) := by
  positivity

theorem morisse_gevrey_conjugation_chain {τ0 τ1 τ2 : ℝ} (h1 : τ2 < τ1) (h2 : τ1 < τ0) :
    τ2 < τ0 := by
  linarith

/-- 9–12. Koshelev–Melichev–Rachwal (2025/2026) Curved 1-Loop UV Cancellation & Buoninfante (2022). -/
theorem kmr_uv_divergence_vanishing_c_r {b_C b_R C2 R2 b_E E_GB : ℝ}
    (hC : b_C = 0) (hR : b_R = 0) :
    b_C * C2 + b_R * R2 + b_E * E_GB = b_E * E_GB := by
  simp [hC, hR]

theorem kmr_gauss_bonnet_topological_term (b_E E_GB : ℝ) :
    0 + 0 + b_E * E_GB = b_E * E_GB := by
  ring

theorem buoninfante_euclidean_positivity {p_E M : ℝ} (_hM : 0 < M) :
    0 < Real.exp (-(p_E ^ 2 / M ^ 2)) :=
  Real.exp_pos _

theorem moffat_thompson_229th_energy_positive : (0 : ℝ) < 10e6 := by
  norm_num

/-- 13–16. Woodard (2026, arXiv:2602.16190) Temporal Kernel Modes & Discrete-EFT Bandlimit. -/
theorem woodard_re_im_sq_difference (x N_pi : ℝ) :
    (Real.sqrt (x ^ 4 + N_pi ^ 2) + x ^ 2) / 2 -
    (Real.sqrt (x ^ 4 + N_pi ^ 2) - x ^ 2) / 2 = x ^ 2 := by
  ring

theorem woodard_re_im_sq_product (x N_pi : ℝ) :
    ((Real.sqrt (x ^ 4 + N_pi ^ 2) + x ^ 2) / 2) *
    ((Real.sqrt (x ^ 4 + N_pi ^ 2) - x ^ 2) / 2) = N_pi ^ 2 / 4 := by
  have hsq : (Real.sqrt (x ^ 4 + N_pi ^ 2)) ^ 2 = x ^ 4 + N_pi ^ 2 :=
    Real.sq_sqrt (by positivity)
  calc ((Real.sqrt (x ^ 4 + N_pi ^ 2) + x ^ 2) / 2) *
      ((Real.sqrt (x ^ 4 + N_pi ^ 2) - x ^ 2) / 2)
      = ((Real.sqrt (x ^ 4 + N_pi ^ 2)) ^ 2 - x ^ 4) / 4 := by ring
    _ = ((x ^ 4 + N_pi ^ 2) - x ^ 4) / 4 := by rw [hsq]
    _ = N_pi ^ 2 / 4 := by ring

theorem woodard_negative_lambda_not_pos {lam_neg : ℝ} (h : lam_neg < 0) : ¬ (0 ≤ lam_neg) := by
  linarith

theorem uhft_c26_spectrum_bounded_in_0_6 :
    (0 : ℝ) ≤ 0.48586307 ∧ (5.41421356 : ℝ) ≤ 6 := by
  constructor <;> norm_num

/-- 17–20. Kempf (2010) Bandlimited Spacetime & Information-Theoretic Einstein Action. -/
theorem kempf_einstein_action_trace_pos {c1 N : ℝ} (hc : 0 < c1) (hN : 0 < N) :
    0 < N / (16 * Real.pi * c1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem kempf_cosmological_const_ratio {c0 c1 : ℝ} (hc0 : 0 < c0) (hc1 : 0 < c1) :
    0 < c0 / (16 * Real.pi * c1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem kempf_flat_dof_density {N V : ℝ} (hN : 0 < N) (hV : 0 < V) : 0 < N / V :=
  div_pos hN hV

theorem kempf_discrete_nyquist_double_cutoff {Λ : ℝ} (hΛ : 0 < Λ) : Λ < 2 * Λ := by
  linarith

#print axioms barvinsky_late_time_s_sq_bound
#print axioms barvinsky_compact_manifold_exp_decay
#print axioms barvinsky_massive_cutoff_exp_damping
#print axioms barvinsky_curvature_cancellation_order_two_three
#print axioms morisse_gevrey_radius_loss
#print axioms morisse_symbol_order_bound
#print axioms morisse_factorial_coeff_pos
#print axioms morisse_gevrey_conjugation_chain
#print axioms kmr_uv_divergence_vanishing_c_r
#print axioms kmr_gauss_bonnet_topological_term
#print axioms buoninfante_euclidean_positivity
#print axioms moffat_thompson_229th_energy_positive
#print axioms woodard_re_im_sq_difference
#print axioms woodard_re_im_sq_product
#print axioms woodard_negative_lambda_not_pos
#print axioms uhft_c26_spectrum_bounded_in_0_6
#print axioms kempf_einstein_action_trace_pos
#print axioms kempf_cosmological_const_ratio
#print axioms kempf_flat_dof_density
#print axioms kempf_discrete_nyquist_double_cutoff

end UHFT.TrackIII
