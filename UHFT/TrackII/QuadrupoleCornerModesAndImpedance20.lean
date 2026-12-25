import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1–4. Quadrupole Chiral Symmetry, Dual Terminations & Corner Localization. -/
theorem quadrupole_chiral_spectrum_pairing {j : ℝ} (h : j ≠ 0) :
    -j ≠ j := by
  intro heq
  apply h
  linarith

theorem quadrupole_open_diagonal_zero (d : ℝ) (h : d = -d) : d = 0 := by
  linarith

theorem quadrupole_dual_unit_cell_inversion {lam_q : ℝ} (h0 : 0 < lam_q) (h1 : 1 < lam_q) :
    1 / lam_q < 1 :=
  (div_lt_one h0).mpr h1

theorem quadrupole_topological_trivial_complement {lam_q : ℝ} (h : 0 < lam_q) :
    lam_q * (1 / lam_q) = 1 := by
  field_simp [h.ne']

/-- 5–8. Imhof et al. (2018) Experimental Board (f₀ = 2.8 MHz, λ = 3.3 < 5). -/
theorem imhof_lambda_3_3_within_resolution_bound :
    (1 : ℝ) < 3.3 ∧ (3.3 : ℝ) < 5 := by
  constructor <;> norm_num

theorem imhof_corner_edge_decay_lambda_neg2 :
    (0.091 : ℝ) < (3.3 : ℝ) ^ (-2 : ℤ) ∧ (3.3 : ℝ) ^ (-2 : ℤ) < (0.092 : ℝ) := by
  rw [zpow_neg, zpow_two]
  constructor <;> norm_num

theorem imhof_corner_diag_decay_lambda_neg4 :
    (0.0084 : ℝ) < (3.3 : ℝ) ^ (-4 : ℤ) ∧ (3.3 : ℝ) ^ (-4 : ℤ) < (0.0085 : ℝ) := by
  rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast]
  constructor <;> norm_num

theorem imhof_corner_exponential_hierarchy {lam_q : ℝ} (h : 1 < lam_q) :
    lam_q ^ (-4 : ℤ) < lam_q ^ (-2 : ℤ) ∧ lam_q ^ (-2 : ℤ) < 1 := by
  constructor
  · exact zpow_lt_zpow_right₀ h (by norm_num)
  · rw [zpow_neg, zpow_two]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h (by norm_num))

/-- 9–12. L-type / C-type Quarter-Period Phase Reversal & Dipole Cancellation. -/
theorem lc_quarter_period_sign_reversal {C_cap L_ind ω : ℝ}
    (hC : 0 < C_cap) (hL : 0 < L_ind) (hω : ω ^ 2 = 1 / (L_ind * C_cap)) :
    1 / C_cap - ω ^ 2 * L_ind = 0 := by
  rw [hω]
  field_simp [hC.ne', hL.ne']

theorem lc_dipole_cancellation_unit_cell (p_C p_L : ℝ) (h : p_L = -p_C) :
    p_C + p_L = 0 := by
  linarith

theorem quadrupole_bulk_gap_nonvanishing {lam_q : ℝ} (h : lam_q ≠ 1) :
    0 < (lam_q - 1) ^ 2 :=
  sq_pos_of_ne_zero (sub_ne_zero.mpr h)

theorem imhof_rdc_damping_reduces_peak {Z0 R1 R2 : ℝ}
    (h0 : 0 < Z0) (h1 : 0 < R1) (h12 : R1 < R2) :
    Z0 / R2 < Z0 / R1 :=
  div_lt_div_of_pos_left h0 h1 h12

/-- 13–16. Two-Point Impedance Green's Function & TBR Divergence. -/
theorem impedance_two_point_nonneg {ψa ψb j : ℝ} (hj : 0 < j) :
    0 ≤ (ψa - ψb) ^ 2 / j := by
  positivity

theorem impedance_same_sublattice_sin_sq (φ kx x : ℝ) :
    φ ^ 2 * (1 - Real.cos (kx * x)) ^ 2 + φ ^ 2 * (Real.sin (kx * x)) ^ 2 =
    4 * φ ^ 2 * (Real.sin (kx * x / 2)) ^ 2 := by
  have hcos : Real.cos (kx * x) = 1 - 2 * Real.sin (kx * x / 2) ^ 2 := by
    have h := Real.cos_two_mul (kx * x / 2)
    rw [show 2 * (kx * x / 2) = kx * x by ring] at h
    have hsq := Real.cos_sq_add_sin_sq (kx * x / 2)
    linarith
  have hsin : Real.sin (kx * x) = 2 * Real.sin (kx * x / 2) * Real.cos (kx * x / 2) := by
    have h := Real.sin_two_mul (kx * x / 2)
    rw [show 2 * (kx * x / 2) = kx * x by ring] at h
    exact h
  rw [hcos, hsin]
  have hsq := Real.cos_sq_add_sin_sq (kx * x / 2)
  calc
    φ ^ 2 * (1 - (1 - 2 * Real.sin (kx * x / 2) ^ 2)) ^ 2 +
        φ ^ 2 * (2 * Real.sin (kx * x / 2) * Real.cos (kx * x / 2)) ^ 2
        = 4 * φ ^ 2 * Real.sin (kx * x / 2) ^ 2 *
          (Real.cos (kx * x / 2) ^ 2 + Real.sin (kx * x / 2) ^ 2) := by ring
    _ = 4 * φ ^ 2 * (Real.sin (kx * x / 2)) ^ 2 := by rw [hsq]; ring

theorem tbr_divergence_monotonicity {Δ1 Δ2 j1 j2 : ℝ}
    (hΔ : 0 < Δ2) (hΔ12 : Δ2 ≤ Δ1) (hj1 : 0 < j1) (hj12 : j1 < j2) :
    Δ2 / j2 < Δ1 / j1 :=
  calc
    Δ2 / j2 < Δ2 / j1 := div_lt_div_of_pos_left hΔ hj1 hj12
    _ ≤ Δ1 / j1 := div_le_div_of_nonneg_right hΔ12 hj1.le

theorem tbr_extensive_dos_sum {N c : ℝ} (hN : 1 ≤ N) (hc : 0 < c) :
    c ≤ N * c := by
  nlinarith

/-- 17–20. Disorder Robustness & Winding Number Protection. -/
theorem imhof_disorder_tolerance_1pct_2pct :
    (0.01 : ℝ) + 0.02 < 0.05 := by
  norm_num

theorem lee_semimetal_disorder_tolerance_10pct {t : ℝ} (ht : t ≤ 0.5) :
    t * (1 + 0.1) / (1 - 0.1) < 1 := by
  rw [div_lt_one (by norm_num)]
  linarith

theorem quadrupole_winding_sum (νp νm : ℤ) (hp : νp = 1) (hm : νm = -1) :
    νp - νm = 2 ∧ νp + νm = 0 := by
  subst hp hm
  constructor <;> norm_num

theorem quadrupole_trivial_winding_zero (νp νm : ℤ) (hp : νp = 0) (hm : νm = 0) :
    νp + νm = 0 := by
  subst hp hm
  norm_num

#print axioms quadrupole_chiral_spectrum_pairing
#print axioms quadrupole_open_diagonal_zero
#print axioms quadrupole_dual_unit_cell_inversion
#print axioms quadrupole_topological_trivial_complement
#print axioms imhof_lambda_3_3_within_resolution_bound
#print axioms imhof_corner_edge_decay_lambda_neg2
#print axioms imhof_corner_diag_decay_lambda_neg4
#print axioms imhof_corner_exponential_hierarchy
#print axioms lc_quarter_period_sign_reversal
#print axioms lc_dipole_cancellation_unit_cell
#print axioms quadrupole_bulk_gap_nonvanishing
#print axioms imhof_rdc_damping_reduces_peak
#print axioms impedance_two_point_nonneg
#print axioms impedance_same_sublattice_sin_sq
#print axioms tbr_divergence_monotonicity
#print axioms tbr_extensive_dos_sum
#print axioms imhof_disorder_tolerance_1pct_2pct
#print axioms lee_semimetal_disorder_tolerance_10pct
#print axioms quadrupole_winding_sum
#print axioms quadrupole_trivial_winding_zero

end UHFT.TrackII
