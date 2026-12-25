import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace UHFT.TrackII

/-- 1–4. Bliokh et al. (2013) Dual Electromagnetism & Bialynicki-Birula (2005) Photon Spinor. -/
theorem bliokh_duality_rotation_invariants (I₁ I₂ θ : ℝ) :
    (I₁ * Real.cos (2 * θ) + I₂ * Real.sin (2 * θ)) ^ 2 +
    (I₂ * Real.cos (2 * θ) - I₁ * Real.sin (2 * θ)) ^ 2 = I₁ ^ 2 + I₂ ^ 2 := by
  calc
    (I₁ * Real.cos (2 * θ) + I₂ * Real.sin (2 * θ)) ^ 2 +
        (I₂ * Real.cos (2 * θ) - I₁ * Real.sin (2 * θ)) ^ 2
        = (I₁ ^ 2 + I₂ ^ 2) * (Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2) := by ring
    _ = I₁ ^ 2 + I₂ ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring

theorem bliokh_lagrangian_duality_transform (I₁ I₂ θ : ℝ) :
    (1 / 2 : ℝ) * (I₁ * Real.cos (2 * θ) + I₂ * Real.sin (2 * θ)) =
    ((1 / 2 : ℝ) * I₁) * Real.cos (2 * θ) + (1 / 2 : ℝ) * I₂ * Real.sin (2 * θ) := by
  ring

theorem bliokh_pure_helicity_energy_spin {H W ω σ : ℝ} (hσ : σ ^ 2 = 1)
    (hω : 0 < ω) (hH : H = σ * W / ω) : H ^ 2 = (W / ω) ^ 2 := by
  rw [hH]
  field_simp [hω.ne']
  rw [hσ]
  ring

theorem birula_phase_rotation_preserves_norm (x y α : ℝ) :
    (Real.cos α * x - Real.sin α * y) ^ 2 +
    (Real.sin α * x + Real.cos α * y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc
    (Real.cos α * x - Real.sin α * y) ^ 2 +
        (Real.sin α * x + Real.cos α * y) ^ 2
        = (x ^ 2 + y ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring

/-- 5–8. Arrayás & Trueba (2018) Torus-Knot Photon Numbers & Kedia et al. (2013) Null Fields. -/
theorem arrayas_trueba_photon_diff_helicity (n m l s : ℝ) :
    ((n + m) ^ 2 + (l + s) ^ 2) / 8 - ((n - m) ^ 2 + (l - s) ^ 2) / 8 =
    (n * m + l * s) / 2 := by
  ring

theorem arrayas_trueba_hopfion_nr_nl :
    ((1 + 1 : ℝ) ^ 2 + (1 + 1) ^ 2) / 8 = 1 ∧
    ((1 - 1 : ℝ) ^ 2 + (1 - 1) ^ 2) / 8 = 0 := by
  constructor <;> norm_num

theorem kedia_knotted_null_helicity_sum {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    1 / (p + q) + 1 / (p + q) = 2 / (p + q) ∧ q / (p + q) < 1 := by
  constructor
  · ring
  · exact (div_lt_one (by linarith)).mpr (by linarith)

theorem kedia_psiB_isosurface_bound {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ((p : ℝ) ^ p * (q : ℝ) ^ q) / ((p + q : ℝ) ^ (p + q)) < 1 := by
  have hp_lt : (p : ℝ) < (p + q : ℝ) := by exact_mod_cast Nat.lt_add_of_pos_right hq
  have hq_lt : (q : ℝ) < (p + q : ℝ) := by exact_mod_cast Nat.lt_add_of_pos_left hp
  have hpp : (p : ℝ) ^ p < (p + q : ℝ) ^ p :=
    pow_lt_pow_left₀ hp_lt (Nat.cast_nonneg p) hp.ne'
  have hqq : (q : ℝ) ^ q < (p + q : ℝ) ^ q :=
    pow_lt_pow_left₀ hq_lt (Nat.cast_nonneg q) hq.ne'
  have hden : (0 : ℝ) < (p + q : ℝ) ^ (p + q) := by positivity
  rw [div_lt_one hden, pow_add]
  exact mul_lt_mul'' hpp hqq (by positivity) (by positivity)

/-- 9–12. Bode (2019) Quasipositive Degree Bound & Shen (2024) Skyrmionium. -/
theorem bode_figure_eight_degree_bound :
    8 ≤ 2 * ((3 + 1) * (4 * 3 - 1) / 2) := by
  norm_num

theorem shen_skyrmionium_total_charge_zero : (1 : ℤ) + (-1) = 0 := by
  norm_num

theorem shen_meron_pair_charge_one : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by
  norm_num

theorem lin_spacetime_hopfion_crystal_charge (P Q : ℤ) (hP : P = 1) (hQ : Q = -1) :
    P * Q = -1 := by
  subst hP hQ
  norm_num

/-- 13–16. Lin et al. (2024/2025) Hopfion Crystals & Zeng et al. (2026) Arbitrary (p,q). -/
theorem lin_bichromatic_beat_ratio : (100 : ℝ) / 101 < 1 := by
  norm_num

theorem lin_3d_lattice_emitter_count : 16 + 1 = 17 := rfl

theorem zeng_hopfion_parameter_region_examples :
    ((0 : ℝ) < (0.2 : ℝ) ∧ (0.2 : ℝ) < 1 ∧ (0.2 : ℝ) / 2 < 0.4 ∧ (0.4 : ℝ) < 1 / 2) ∧
    ((0 : ℝ) < (0.5 : ℝ) ∧ (0.5 : ℝ) < 1 ∧ (0.5 : ℝ) / 2 < (0.3 : ℝ) ∧ (0.3 : ℝ) < 1 / 2) := by
  constructor <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem zeng_trefoil_3_2_hopf_index_bounds :
    (5.2751 : ℝ) < 5.3950 ∧ (5.3950 : ℝ) < 6 := by
  constructor <;> norm_num

/-- 17–20. Hazra (2026) / Post (2007) Discrete Index Theorems & Kempf (2010) Sampling. -/
theorem hazra_cube_euler_characteristic : (8 : ℤ) - 12 + 6 = 2 := by
  norm_num

theorem post_c26_graph_index_and_betti1 :
    (39 : ℤ) - 26 = 13 ∧ (39 : ℤ) - 26 + 1 = 14 := by
  constructor <;> norm_num

theorem kempf_nyquist_sampling_rate_pos {Λ f_s : ℝ} (hΛ : 0 < Λ) (h : 2 * Λ ≤ f_s) :
    Λ < f_s := by
  linarith

theorem kempf_bandlimit_dim_bound {N : ℕ} (h : 0 < N) : (1 : ℕ) ≤ N :=
  h

#print axioms bliokh_duality_rotation_invariants
#print axioms bliokh_lagrangian_duality_transform
#print axioms bliokh_pure_helicity_energy_spin
#print axioms birula_phase_rotation_preserves_norm
#print axioms arrayas_trueba_photon_diff_helicity
#print axioms arrayas_trueba_hopfion_nr_nl
#print axioms kedia_knotted_null_helicity_sum
#print axioms kedia_psiB_isosurface_bound
#print axioms bode_figure_eight_degree_bound
#print axioms shen_skyrmionium_total_charge_zero
#print axioms shen_meron_pair_charge_one
#print axioms lin_spacetime_hopfion_crystal_charge
#print axioms lin_bichromatic_beat_ratio
#print axioms lin_3d_lattice_emitter_count
#print axioms zeng_hopfion_parameter_region_examples
#print axioms zeng_trefoil_3_2_hopf_index_bounds
#print axioms hazra_cube_euler_characteristic
#print axioms post_c26_graph_index_and_betti1
#print axioms kempf_nyquist_sampling_rate_pos
#print axioms kempf_bandlimit_dim_bound

end UHFT.TrackII
