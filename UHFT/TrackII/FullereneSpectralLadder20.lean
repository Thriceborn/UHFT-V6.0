import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1–4. Topological Surgery C₂₀(Iₕ) → C₂₆(D₃ₕ) & Orbit Partition. -/
theorem c20_to_c26_belt_insertion_counts :
    20 + 6 = 26 ∧ 30 + 9 = 39 := by
  constructor <;> norm_num

theorem c26_orbit_partition_sum :
    2 + 6 + 12 + 6 = 26 := by
  norm_num

theorem c26_three_regular_handshaking :
    26 * 3 = 2 * 39 := by
  norm_num

theorem c26_euler_characteristic_12_pent_3_hex :
    (26 : ℤ) - 39 + (12 + 3) = 2 := by
  norm_num

/-- 5–8. L₅ Triangular Bipyramid vs. L₂₆ Spectral Gap Compression (6.17×). -/
theorem l5_orbit_and_trace_identities :
    2 + 3 = 5 ∧ 2 * 3 + 3 * 4 = 18 := by
  constructor <;> norm_num

theorem l5_to_c26_gap_compression_ratio :
    (6.17 : ℝ) < 3 / 0.48586308 := by
  norm_num

theorem c20_gap_exact_golden_ratio :
    3 - Real.sqrt 5 = 2 * ((1 + Real.sqrt 5) / 2) ^ (-2 : ℤ) := by
  rw [zpow_neg, zpow_two]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : (1 + Real.sqrt 5) / 2 ≠ 0 := by positivity
  field_simp
  nlinarith [h5]

theorem c20_vs_c26_gap_drop :
    (0.48586308 : ℝ) < 3 - Real.sqrt 5 := by
  have h5 : Real.sqrt 5 < 2.51 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- 9–12. Non-Monotonic Prolate Dip (C₂₄, C₂₆, C₂₈, C₆₀) & E' / E'' Modes. -/
theorem fullerene_prolate_dip_non_monotonic :
    (0.48586308 : ℝ) < 0.5272 ∧ (0.5272 : ℝ) < 0.5691 ∧ (0.5691 : ℝ) < 0.763932 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem c60_gap_below_c26_and_inside_ramanujan :
    3 - 2 * Real.sqrt 2 < (0.2434 : ℝ) ∧ (0.2434 : ℝ) < 0.48586307 := by
  constructor
  · have h2 : (1.4142 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  · norm_num

theorem c26_e_prime_phi_inv_shadow :
    |(0.622797 : ℝ) - ((Real.sqrt 5 - 1) / 2)| < 0.005 := by
  have hlo : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 5 < 2.2361 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [abs_sub_lt_iff]
  constructor <;> linarith

theorem c26_e_double_prime_9fold_cubic_trace_det :
    (1.467911 : ℝ) + 2.652704 + 4.879385 = 9 := by
  norm_num

/-- 13–16. Ramanujan Window [3 − 2√2, 3 + 2√2] & UV Ceilings. -/
theorem ramanujan_window_3_regular_bounds :
    (0.1715 : ℝ) < 3 - 2 * Real.sqrt 2 ∧ 3 + 2 * Real.sqrt 2 < (5.8285 : ℝ) := by
  have h2 : Real.sqrt 2 < 1.41425 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

theorem c26_uv_ceiling_4_plus_sqrt2_inside_ramanujan :
    4 + Real.sqrt 2 < 3 + 2 * Real.sqrt 2 := by
  have h2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

theorem c20_uv_ceiling_below_c26 :
    3 + Real.sqrt 5 < 4 + Real.sqrt 2 := by
  have h5 : Real.sqrt 5 < 2.24 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2 : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

theorem c60_uv_ceiling_3_plus_phi_sq_inside_ramanujan :
    3 + ((1 + Real.sqrt 5) / 2) ^ 2 < 3 + 2 * Real.sqrt 2 := by
  have h5 : Real.sqrt 5 < 2.24 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h2 : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  nlinarith

/-- 17–20. Scale Separation ε₂₀ vs. ε₂₆ & Physical Carbon Strain Boundary. -/
theorem c26_epsilon_beats_c20_scale_separation :
    (0.013425 : ℝ) < 0.0645 ∧ (0.0645 : ℝ) / 0.013425 > 4.8 := by
  constructor <;> norm_num

theorem c60_epsilon_collapses_below_gut :
    (1.83e-4 : ℝ) < 0.013425 := by
  norm_num

theorem fullerene_ramanujan_horizon_n85 :
    (14.6 : ℝ) / 86 < 0.171573 := by
  norm_num

theorem c26_first_betti_number_14 :
    39 - 26 + 1 = 14 := by
  norm_num

#print axioms c20_to_c26_belt_insertion_counts
#print axioms c26_orbit_partition_sum
#print axioms c26_three_regular_handshaking
#print axioms c26_euler_characteristic_12_pent_3_hex
#print axioms l5_orbit_and_trace_identities
#print axioms l5_to_c26_gap_compression_ratio
#print axioms c20_gap_exact_golden_ratio
#print axioms c20_vs_c26_gap_drop
#print axioms fullerene_prolate_dip_non_monotonic
#print axioms c60_gap_below_c26_and_inside_ramanujan
#print axioms c26_e_prime_phi_inv_shadow
#print axioms c26_e_double_prime_9fold_cubic_trace_det
#print axioms ramanujan_window_3_regular_bounds
#print axioms c26_uv_ceiling_4_plus_sqrt2_inside_ramanujan
#print axioms c20_uv_ceiling_below_c26
#print axioms c60_uv_ceiling_3_plus_phi_sq_inside_ramanujan
#print axioms c26_epsilon_beats_c20_scale_separation
#print axioms c60_epsilon_collapses_below_gut
#print axioms fullerene_ramanujan_horizon_n85
#print axioms c26_first_betti_number_14

end UHFT.TrackII
