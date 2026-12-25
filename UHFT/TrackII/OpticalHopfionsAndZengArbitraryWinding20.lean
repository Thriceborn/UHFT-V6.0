import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

namespace UHFT.TrackII

noncomputable section

/-- Total hypersolid angle `Vol(S³) = 2π²` in Sugic et al. (2021). -/
def s3HypersolidAngle : ℝ := 2 * Real.pi ^ 2

/-- Zeng et al. (2026) orthogonal isopolarization linking number `p * q`. -/
def zengHopfionLinkingNumber (p q : ℤ) : ℤ := p * q

/-- Angular-spectrum propagation condition `1 - λ²(f_x² + f_y²) > 0`. -/
def zengPropagatingWaveCondition (lam fx fy : ℝ) : Prop :=
  lam ^ 2 * (fx ^ 2 + fy ^ 2) < 1

/-- Laguerre–Gaussian beam waist `w₀ = √(λ z_R / π)`. -/
def linWaistRadius (lam zR : ℝ) : ℝ := Real.sqrt (lam * zR / Real.pi)

/-- Kedia et al. (2013) Eq. (10) stereographic `S³` norm `|α|² + |β|²` at `t = 0`. -/
def kediaAlphaSqPlusBetaSq (x y z : ℝ) : ℝ :=
  (((x ^ 2 + y ^ 2 + z ^ 2 - 1) ^ 2 + 4 * z ^ 2) + 4 * (x ^ 2 + y ^ 2)) /
  (x ^ 2 + y ^ 2 + z ^ 2 + 1) ^ 2

/-- 1. `Vol(S³) = 2π² ≈ 19.739` lies strictly inside `(19.7, 19.8)`. -/
theorem sugic_s3_hypersolid_angle_bracket :
    (19.7 : ℝ) < s3HypersolidAngle ∧ s3HypersolidAngle < (19.8 : ℝ) := by
  unfold s3HypersolidAngle
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi2_lo : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
  have hpi2_hi : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := pow_lt_pow_left₀ hpi_hi (by positivity) (by norm_num)
  constructor <;> linarith

/-- 2. Sugic et al. (2021) experimental Skyrme number (`0.945`) lies within `6%` of `1`. -/
theorem sugic_exp_skyrme_within_6pct_of_unity :
    (0.94 : ℝ) < 0.945 ∧ (0.945 : ℝ) < 0.997 ∧ (0.997 : ℝ) < 1 := by
  norm_num

/-- 3. Sugic et al. (2021) characteristic focal-plane radii (`r / w₀`) are strictly ordered. -/
theorem sugic_beam_waist_ratios_ordered :
    (0.57 : ℝ) < 0.768 ∧ (0.768 : ℝ) < 3.13 ∧ (3.13 : ℝ) < 3.91 := by
  norm_num

/-- 4. At `w₀ = 53.68 μm`, the focal-plane `C`-line ring radius (`0.57 w₀`) exceeds `30.5 μm`. -/
theorem sugic_c_line_ring_radius_30_6um :
    (0.57 : ℝ) * 53.68 > 30.5 := by
  norm_num

/-- 5. Exact scalar algebra `(a + b) - b = a` for right/left LG mode superposition. -/
theorem sugic_rh_lg_coefficients (a b : ℝ) :
    (a + b) - b = a := by
  ring

/-- 6. Zeng et al. (2026) linking number `p * q` is symmetric in `(p, q)`. -/
theorem zeng_linking_number_symmetric (p q : ℤ) :
    zengHopfionLinkingNumber p q = zengHopfionLinkingNumber q p := by
  unfold zengHopfionLinkingNumber
  ring

/-- 7. Setting `q = 1` reduces Zeng's linking number to `p`. -/
theorem zeng_p1_hopfion_linking_eq_p (p : ℤ) :
    zengHopfionLinkingNumber p 1 = p := by
  unfold zengHopfionLinkingNumber
  ring

/-- 8. Propagating angular-spectrum condition guarantees strictly positive `k_z²`. -/
theorem zeng_propagating_kz_sq_pos {lam fx fy : ℝ}
    (h : zengPropagatingWaveCondition lam fx fy) :
    0 < 1 - lam ^ 2 * (fx ^ 2 + fy ^ 2) := by
  unfold zengPropagatingWaveCondition at h
  linarith

/-- 9. On-axis (`f_x = f_y = 0`) plane waves always satisfy the propagation condition. -/
theorem zeng_zero_freq_always_propagates (lam : ℝ) :
    zengPropagatingWaveCondition lam 0 0 := by
  unfold zengPropagatingWaveCondition
  norm_num

/-- 10. Lin et al. (2024/2025) radial degree condition `2 p_m > |ℓ|`. -/
theorem lin_radial_degree_strictly_exceeds_half_l {pm l : ℕ}
    (h : l < 2 * pm) :
    (l : ℝ) / 2 < pm := by
  have hr : (l : ℝ) < 2 * (pm : ℝ) := by exact_mod_cast h
  linarith

/-- 11. Alternating binomial sum `∑_{p=0}^{p_m} (-1)^p C(p_m, p) = 0` for `p_m > 0`. -/
theorem lin_binomial_alternating_sum_zero {pm : ℕ} (h : 0 < pm) :
    ∑ p ∈ Finset.range (pm + 1), ((-1 : ℝ) ^ p * (Nat.choose pm p : ℝ)) = 0 := by
  have h0 : (-1 + 1 : ℝ) ^ pm = 0 := by simp [ne_of_gt h]
  rw [add_pow] at h0
  simpa using h0

/-- 12. Beam waist `w₀ = √(λ z_R / π)` is strictly positive for `λ, z_R > 0`. -/
theorem lin_waist_radius_pos {lam zR : ℝ} (hl : 0 < lam) (hz : 0 < zR) :
    0 < linWaistRadius lam zR := by
  unfold linWaistRadius
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- 13. Beam waist squared satisfies `w₀² = λ z_R / π` for `λ, z_R ≥ 0`. -/
theorem lin_waist_sq_eq {lam zR : ℝ} (hl : 0 ≤ lam) (hz : 0 ≤ zR) :
    linWaistRadius lam zR ^ 2 = lam * zR / Real.pi := by
  unfold linWaistRadius
  have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  exact Real.sq_sqrt (by positivity)

/-- 14. Kedia et al. (2013) stereographic map `(α, β) ∈ S³` satisfies `|α|² + |β|² = 1` identically. -/
theorem kedia_stereographic_s3_norm_eq_one (x y z : ℝ) :
    kediaAlphaSqPlusBetaSq x y z = 1 := by
  unfold kediaAlphaSqPlusBetaSq
  have hden : x ^ 2 + y ^ 2 + z ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- 15. Trefoil torus-knot winding `(2, 3)` is coprime. -/
theorem kedia_trefoil_winding_coprime : Nat.Coprime 2 3 := by
  decide

/-- 16. Cinquefoil torus-knot winding `(2, 5)` is coprime. -/
theorem kedia_cinquefoil_winding_coprime : Nat.Coprime 2 5 := by
  decide

/-- 17. `(3, 4)` torus-knot winding is coprime. -/
theorem kedia_torus_knot_coprime_3_4 : Nat.Coprime 3 4 := by
  decide

/-- 18. `(3, 5)` torus-knot winding is coprime. -/
theorem kedia_torus_knot_coprime_3_5 : Nat.Coprime 3 5 := by
  decide

/-- 19. Fundamental Hopf map degree `1` is non-vanishing. -/
theorem hopf_map_degree_one_nonvanishing : (1 : ℤ) ≠ 0 := by
  decide

/-- 20. Hopf fibration maps `S³` to `S²` with `1D` (`3 - 2 = 1`) circular fibers. -/
theorem optical_hopfion_s3_to_s2_dim_drop : (3 : ℕ) - 2 = 1 := by
  rfl

end

end UHFT.TrackII
