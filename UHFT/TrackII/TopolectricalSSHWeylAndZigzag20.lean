import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1–4. 1D SSH Topolectrical Circuit: Dimerization Ratio, Resonance & Experimental Bounds. -/
theorem ssh_dimerization_topological_iff {C1 C2 : ℝ} (_h1 : 0 < C1) (h2 : 0 < C2) :
    C1 / C2 < 1 ↔ C1 < C2 :=
  div_lt_one h2

theorem ssh_experimental_dimerization_t :
    (0.1 : ℝ) / 0.22 < 1 ∧ (1 : ℝ) < 0.22 / 0.1 := by
  constructor
  · rw [div_lt_one (by norm_num)]
    norm_num
  · rw [lt_div_iff₀ (by norm_num)]
    norm_num

theorem ssh_experimental_t_022_vs_4_5 :
    (0.22 : ℝ) < 1 ∧ (1 : ℝ) < 4.5 := by
  constructor <;> norm_num

theorem ssh_resonant_freq_sq_pos {L C1 C2 : ℝ} (hL : 0 < L) (hC1 : 0 < C1) (hC2 : 0 < C2) :
    0 < 1 / (L * (C1 + C2)) := by
  positivity

/-- 5–8. SSH Midgap Boundary Mode ψ₀(n) = ((-t)^n V₀, 0) & Exponential Decay. -/
theorem ssh_midgap_amplitude_decay {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (n : ℕ) (hn : 0 < n) :
    |(-t) ^ n| < 1 := by
  rw [abs_pow, abs_neg, abs_of_pos ht0]
  exact pow_lt_one₀ ht0.le ht1 hn.ne'

theorem ssh_midgap_even_site_pos {t : ℝ} (ht : 0 < t) (k : ℕ) :
    0 < (-t) ^ (2 * k) := by
  rw [pow_mul, neg_sq]
  positivity

theorem ssh_midgap_odd_site_neg {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (-t) ^ (2 * k + 1) < 0 := by
  rw [pow_succ, pow_mul, neg_sq]
  have h : 0 < (t ^ 2) ^ k := by positivity
  nlinarith

theorem ssh_spectral_gap_pos {C1 C2 : ℝ} (h : C1 ≠ C2) :
    0 < |C2 - C1| :=
  abs_pos.mpr (sub_ne_zero.mpr h.symm)

/-- 9–12. SSH Bloch Laplacian Dispersion & Gap Closure at t = 1, k_x = π. -/
theorem ssh_bloch_offdiag_norm_sq (C1 C2 kx : ℝ) :
    (C1 + C2 * Real.cos kx) ^ 2 + (C2 * Real.sin kx) ^ 2 =
    C1 ^ 2 + C2 ^ 2 + 2 * C1 * C2 * Real.cos kx := by
  calc
    (C1 + C2 * Real.cos kx) ^ 2 + (C2 * Real.sin kx) ^ 2
        = C1 ^ 2 + 2 * C1 * C2 * Real.cos kx + C2 ^ 2 * (Real.cos kx ^ 2 + Real.sin kx ^ 2) := by
          ring
    _ = C1 ^ 2 + C2 ^ 2 + 2 * C1 * C2 * Real.cos kx := by
          rw [Real.cos_sq_add_sin_sq]
          ring

theorem ssh_bloch_norm_sq_lower_bound {C1 C2 : ℝ} (h1 : 0 ≤ C1) (h2 : 0 ≤ C2) (kx : ℝ) :
    (C1 - C2) ^ 2 ≤ (C1 + C2 * Real.cos kx) ^ 2 + (C2 * Real.sin kx) ^ 2 := by
  rw [ssh_bloch_offdiag_norm_sq]
  have hcos : -1 ≤ Real.cos kx := Real.neg_one_le_cos kx
  have hprod : 0 ≤ C1 * C2 := mul_nonneg h1 h2
  nlinarith

theorem ssh_gap_closes_at_pi_when_equal (C : ℝ) :
    (C + C * Real.cos Real.pi) ^ 2 + (C * Real.sin Real.pi) ^ 2 = 0 := by
  rw [Real.cos_pi, Real.sin_pi]
  ring

theorem ssh_grounding_pinned_zero {ω L C1 C2 : ℝ} (hω : 0 < ω) (hL : 0 < L)
    (hres : ω ^ 2 * L * (C1 + C2) = 1) :
    (C1 + C2) - 1 / (ω ^ 2 * L) = 0 := by
  have hne : ω ^ 2 * L ≠ 0 := by positivity
  rw [sub_eq_zero, eq_div_iff hne]
  linarith

/-- 13–16. 2D Zigzag (Graphene-Analog) Circuit & Extensive Edge-Mode Band. -/
theorem zigzag_dimerization_lt_one_iff {α β γ ky : ℝ}
    (hC2 : 0 < γ + 2 * α * Real.cos ky) :
    (γ + 2 * β * Real.cos ky) / (γ + 2 * α * Real.cos ky) < 1 ↔
    0 < (α - β) * Real.cos ky := by
  rw [div_lt_one hC2]
  constructor <;> intro h <;> linarith

theorem zigzag_experimental_params_edge_band {ky : ℝ}
    (hcos : 0 < Real.cos ky) :
    ((0.8 : ℝ) - 0.2) * Real.cos ky > 0 := by
  have h : (0 : ℝ) < 0.8 - 0.2 := by norm_num
  positivity

theorem zigzag_edge_decay_length_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < (-Real.log t)⁻¹ := by
  have hlog : Real.log t < 0 := Real.log_neg ht0 ht1
  positivity

theorem zigzag_bulk_ground_sum_pos {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    0 < 2 * (γ + α + β) := by
  linarith

/-- 17–20. 3D Weyl Topolectrical Circuit: Resonance, Weyl Nodes & TI Duality. -/
theorem weyl_circuit_resonance_match {L α β γ Lz γz : ℝ}
    (h : 2 * L * (α + β + γ) = Lz * γz) (_hpos : 0 < Lz * γz) :
    1 / (2 * L * (α + β + γ)) = 1 / (Lz * γz) := by
  rw [h]

theorem weyl_node_existence_window (lam_w : ℝ) :
    |1 - lam_w| ≤ 1 ↔ 0 ≤ lam_w ∧ lam_w ≤ 2 := by
  rw [abs_sub_le_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem weyl_node_vanishes_at_pi_half (α β γ kz lam_w : ℝ)
    (hkz : Real.cos kz = 1 - lam_w) :
    (γ + 2 * β * Real.cos (Real.pi / 2) +
      (γ + 2 * α * Real.cos (Real.pi / 2)) * Real.cos Real.pi) ^ 2 +
    ((γ + 2 * α * Real.cos (Real.pi / 2)) * Real.sin Real.pi) ^ 2 +
    (2 * (1 - Real.cos kz - lam_w)) ^ 2 = 0 := by
  rw [Real.cos_pi_div_two, Real.cos_pi, Real.sin_pi, hkz]
  ring

theorem ti_circuit_lc_interchange_duality {ω ω_TI : ℝ} (hω : ω ≠ 0) (hTI : ω_TI ≠ 0) :
    1 - ω_TI ^ 2 / (ω_TI ^ 2 / ω) ^ 2 = 1 - ω ^ 2 / ω_TI ^ 2 := by
  field_simp [hω, hTI]

#print axioms ssh_dimerization_topological_iff
#print axioms ssh_experimental_dimerization_t
#print axioms ssh_experimental_t_022_vs_4_5
#print axioms ssh_resonant_freq_sq_pos
#print axioms ssh_midgap_amplitude_decay
#print axioms ssh_midgap_even_site_pos
#print axioms ssh_midgap_odd_site_neg
#print axioms ssh_spectral_gap_pos
#print axioms ssh_bloch_offdiag_norm_sq
#print axioms ssh_bloch_norm_sq_lower_bound
#print axioms ssh_gap_closes_at_pi_when_equal
#print axioms ssh_grounding_pinned_zero
#print axioms zigzag_dimerization_lt_one_iff
#print axioms zigzag_experimental_params_edge_band
#print axioms zigzag_edge_decay_length_pos
#print axioms zigzag_bulk_ground_sum_pos
#print axioms weyl_circuit_resonance_match
#print axioms weyl_node_existence_window
#print axioms weyl_node_vanishes_at_pi_half
#print axioms ti_circuit_lc_interchange_duality

end UHFT.TrackII
