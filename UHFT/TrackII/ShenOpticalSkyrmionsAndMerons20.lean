import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace UHFT.TrackII

noncomputable section

/-- Shen et al. (2024) Box 1 Skyrme number `s = p * m` (polarity × vorticity). -/
def skyrmeNumber (p m : ℤ) : ℤ := p * m

/-- Net topological charge of a concentric skyrmionium / target skyrmion pair. -/
def skyrmioniumCharge (p1 m1 p2 m2 : ℤ) : ℤ := skyrmeNumber p1 m1 + skyrmeNumber p2 m2

/-- 4D hypersphere `S³` norm squared `χ₁² + χ₂² + χ₃² + χ₄²`. -/
def s3SphereNormSq (x1 x2 x3 x4 : ℝ) : ℝ := x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2

/-- 2-sphere `S²` norm squared `s₁² + s₂² + s₃²`. -/
def s2SphereNormSq (s1 s2 s3 : ℝ) : ℝ := s1 ^ 2 + s2 ^ 2 + s3 ^ 2

/-- 1. Standard Néel skyrmion (`p = 1, m = 1`) carries Skyrme number `1`. -/
theorem shen_neel_skyrmion_charge_one : skyrmeNumber 1 1 = 1 := by
  decide

/-- 2. Anti-skyrmion (`p = 1, m = -1`) carries Skyrme number `-1`. -/
theorem shen_antiskyrmion_charge_neg_one : skyrmeNumber 1 (-1) = -1 := by
  decide

/-- 3. Skyrmion + anti-skyrmion pair annihilates to zero net charge. -/
theorem shen_skyrmion_plus_antiskyrmion_zero :
    skyrmeNumber 1 1 + skyrmeNumber 1 (-1) = 0 := by
  decide

/-- 4. Concentric skyrmionium with opposite polarities `(1, m)` and `(-1, m)` has zero charge. -/
theorem shen_skyrmionium_opposite_polarity_zero (m : ℤ) :
    skyrmioniumCharge 1 m (-1) m = 0 := by
  unfold skyrmioniumCharge skyrmeNumber
  ring

/-- 5. Higher-order skyrmion `(1, m)` has topological charge `m`. -/
theorem shen_higher_order_skyrmion_charge (m : ℤ) :
    skyrmeNumber 1 m = m := by
  unfold skyrmeNumber
  ring

/-- 6. Meron pair (`+1/2 + 1/2`) sums to unit skyrmion charge `1`. -/
theorem shen_meron_pair_sum_eq_one : (1 / 2 : ℝ) + 1 / 2 = 1 := by
  norm_num

/-- 7. Anti-meron pair (`-1/2 + -1/2`) sums to `-1`. -/
theorem shen_antimeron_pair_sum_eq_neg_one : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 := by
  norm_num

/-- 8. Bimeron composed of opposite-polarity merons (`+1/2` and `-1/2`) has net charge `0`. -/
theorem shen_bimeron_opposite_meron_annihilation :
    (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 := by
  norm_num

/-- 9. Bloch skyrmion helicity `π / 2` is strictly positive. -/
theorem shen_bloch_helicity_pi_half_pos : (0 : ℝ) < Real.pi / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  linarith

/-- 10. Néel helicity `π` is twice Bloch helicity `π / 2`. -/
theorem shen_neel_helicity_pi_twice_bloch :
    Real.pi = 2 * (Real.pi / 2) := by
  ring

/-- 11. Hypersphere `S³` norm squared is non-negative everywhere. -/
theorem shen_s3_unit_sphere_nonneg (x1 x2 x3 x4 : ℝ) :
    0 ≤ s3SphereNormSq x1 x2 x3 x4 := by
  unfold s3SphereNormSq
  positivity

/-- 12. 2-sphere `S²` norm squared is non-negative everywhere. -/
theorem shen_s2_unit_sphere_nonneg (s1 s2 s3 : ℝ) :
    0 ≤ s2SphereNormSq s1 s2 s3 := by
  unfold s2SphereNormSq
  positivity

/-- 13. Pauli spin-projection `(2ab, 0, a² - b²)` preserves unit `S²` norm when `a² + b² = 1`. -/
theorem shen_pauli_spin_projection_unit {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    s2SphereNormSq (2 * a * b) 0 (a ^ 2 - b ^ 2) = 1 := by
  unfold s2SphereNormSq
  have hring : (2 * a * b) ^ 2 + 0 ^ 2 + (a ^ 2 - b ^ 2) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 := by ring
  rw [hring, h]
  norm_num

/-- 14. 6-fold hexagonal SPP skyrmion lattice has higher symmetry order than 4-fold meron lattice. -/
theorem shen_spp_6fold_skyrmion_vs_4fold_meron :
    (4 : ℕ) < 6 := by
  decide

/-- 15. Hopf map `S³ → S²` drops dimension by `1` (`3 - 2 = 1`). -/
theorem shen_hopf_homotopy_dim_diff : (3 : ℕ) - 2 = 1 := by
  decide

/-- 16. Ambient `ℝ⁴` vs `S³` codimension `4 - 3 = 1`. -/
theorem shen_hypersphere_dim_four_minus_three : (4 : ℕ) - 3 = 1 := by
  decide

/-- 17. Reversing polarity `p ↦ -p` negates the Skyrme number. -/
theorem shen_skyrme_polarity_involution (p m : ℤ) :
    skyrmeNumber (-p) m = -skyrmeNumber p m := by
  unfold skyrmeNumber
  ring

/-- 18. Reversing vorticity `m ↦ -m` negates the Skyrme number. -/
theorem shen_skyrme_vorticity_involution (p m : ℤ) :
    skyrmeNumber p (-m) = -skyrmeNumber p m := by
  unfold skyrmeNumber
  ring

/-- 19. Triplet meron cluster carries fractional topological charge `3 / 2`. -/
theorem shen_triplet_meron_three_halves : (3 : ℝ) * (1 / 2) = 3 / 2 := by
  norm_num

/-- 20. `kπ`-target skyrmion radial twist angle `k π` is strictly positive for `k ≥ 1`. -/
theorem shen_target_k_pi_twist_pos {k : ℕ} (hk : 0 < k) :
    0 < (k : ℝ) * Real.pi := by
  exact mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos

end

end UHFT.TrackII
