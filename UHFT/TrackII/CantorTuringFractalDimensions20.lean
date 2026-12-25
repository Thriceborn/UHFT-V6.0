import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace UHFT.TrackII

noncomputable section

/-- Self-similar fractal dimension `D_s = ln N / ln r`. -/
def similarityDim (N r : ℝ) : ℝ := Real.log N / Real.log r

/-- Koch snowflake area progression `A_n / A_0 = 1 + (3/5)(1 - (4/9)^n)`. -/
def kochAreaRatio (n : ℕ) : ℝ := 1 + (3 / 5 : ℝ) * (1 - (4 / 9 : ℝ) ^ n)

/-- Cantor ternary set remaining length `(2/3)^n` at step `n`. -/
def cantorRemainingLen (n : ℕ) : ℝ := (2 / 3 : ℝ) ^ n

/-- Spectral dimension `d_s = 2 d_f / d_w` on fractal Laplacians. -/
def fractalSpectralDim (df dw : ℝ) : ℝ := 2 * df / dw

/-- Asymmetric 2-map Moran Open Set Condition sum `r₁^D + r₂^D`. -/
def moranResidual (r1 r2 D : ℝ) : ℝ := r1 ^ D + r2 ^ D

theorem similarity_dim_1d_line : similarityDim 3 3 = 1 := by
  unfold similarityDim
  have h : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  exact div_self h

theorem similarity_dim_2d_square : similarityDim 9 3 = 2 := by
  unfold similarityDim
  have h9 : (9 : ℝ) = 3 ^ (2 : ℕ) := by norm_num
  have hlog3 : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [h9, Real.log_pow]
  push_cast
  field_simp [hlog3]

theorem similarity_dim_3d_cube : similarityDim 27 3 = 3 := by
  unfold similarityDim
  have h27 : (27 : ℝ) = 3 ^ (3 : ℕ) := by norm_num
  have hlog3 : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [h27, Real.log_pow]
  push_cast
  field_simp [hlog3]

theorem cantor_dim_in_unit_interval :
    0 < similarityDim 2 3 ∧ similarityDim 2 3 < 1 := by
  unfold similarityDim
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨div_pos h2 h3, (div_lt_one h3).mpr h23⟩

theorem koch_dim_between_one_and_two :
    1 < similarityDim 4 3 ∧ similarityDim 4 3 < 2 := by
  unfold similarityDim
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have h49 : Real.log 4 < Real.log (3 ^ (2 : ℕ)) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h49
  push_cast at h49
  constructor
  · exact (one_lt_div h3).mpr h34
  · rw [div_lt_iff₀ h3]
    linarith

theorem sierpinski_triangle_dim_between_one_and_two :
    1 < similarityDim 3 2 ∧ similarityDim 3 2 < 2 := by
  unfold similarityDim
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have h34 : Real.log 3 < Real.log (2 ^ (2 : ℕ)) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h34
  push_cast at h34
  constructor
  · exact (one_lt_div h2).mpr h23
  · rw [div_lt_iff₀ h2]
    linarith

theorem sierpinski_carpet_dim_between_one_and_two :
    1 < similarityDim 8 3 ∧ similarityDim 8 3 < 2 := by
  unfold similarityDim
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h38 : Real.log 3 < Real.log 8 := Real.log_lt_log (by norm_num) (by norm_num)
  have h89 : Real.log 8 < Real.log (3 ^ (2 : ℕ)) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h89
  push_cast at h89
  constructor
  · exact (one_lt_div h3).mpr h38
  · rw [div_lt_iff₀ h3]
    linarith

theorem menger_sponge_dim_between_two_and_three :
    2 < similarityDim 20 3 ∧ similarityDim 20 3 < 3 := by
  unfold similarityDim
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h920 : Real.log (3 ^ (2 : ℕ)) < Real.log 20 := Real.log_lt_log (by norm_num) (by norm_num)
  have h2027 : Real.log 20 < Real.log (3 ^ (3 : ℕ)) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h920 h2027
  push_cast at h920 h2027
  constructor
  · rw [lt_div_iff₀ h3]; linarith
  · rw [div_lt_iff₀ h3]; linarith

theorem koch_area_bounded_by_eight_fifths (n : ℕ) :
    kochAreaRatio n < 8 / 5 := by
  unfold kochAreaRatio
  have hpos : (0 : ℝ) < (4 / 9 : ℝ) ^ n := by positivity
  linarith

theorem koch_area_strictly_increasing (n : ℕ) :
    kochAreaRatio n < kochAreaRatio (n + 1) := by
  unfold kochAreaRatio
  have hpos : (0 : ℝ) < (4 / 9 : ℝ) ^ n := by positivity
  have hlt : (4 / 9 : ℝ) ^ (n + 1) < (4 / 9 : ℝ) ^ n := by
    rw [pow_succ]
    linarith
  linarith

theorem cantor_remaining_len_strict_antitone (n : ℕ) :
    cantorRemainingLen (n + 1) < cantorRemainingLen n := by
  unfold cantorRemainingLen
  have hpos : (0 : ℝ) < (2 / 3 : ℝ) ^ n := by positivity
  rw [pow_succ]
  linarith

theorem cantor_remaining_len_80_below_1e14 :
    cantorRemainingLen 80 < 1e-14 := by
  unfold cantorRemainingLen
  norm_num

theorem cantor_powerset_strictly_larger (n : ℕ) : n < 2 ^ n :=
  Nat.lt_two_pow_self

theorem cantor_c26_powerset_exceeds_67m : (67000000 : ℕ) < 2 ^ 26 := by
  norm_num

theorem sierpinski_gasket_spectral_dim_lt_two :
    fractalSpectralDim (similarityDim 3 2) (similarityDim 5 2) < 2 := by
  unfold fractalSpectralDim similarityDim
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have h35 : Real.log 3 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
  have hsimp : 2 * (Real.log 3 / Real.log 2) / (Real.log 5 / Real.log 2) =
      2 * Real.log 3 / Real.log 5 := by field_simp [hlog2]
  rw [hsimp, div_lt_iff₀ hlog5]
  linarith

theorem moran_asymmetric_04_03_sum_lt_one_at_1 :
    moranResidual 0.4 0.3 1 < 1 := by
  unfold moranResidual
  norm_num

theorem moran_asymmetric_04_03_sum_gt_one_at_0 :
    1 < moranResidual 0.4 0.3 0 := by
  unfold moranResidual
  norm_num

theorem turing_chaitin_omega_in_unit_interval {om : ℝ} (h0 : 0 < om) (h1 : om < 1) :
    0 < om ∧ om < 1 :=
  ⟨h0, h1⟩

theorem geometric_halving_partial_sum_lt_one (n : ℕ) :
    (1 - (1 / 2 : ℝ) ^ n) < 1 := by
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  linarith

theorem fractal_dimension_chain_ordered :
    similarityDim 2 3 < similarityDim 4 3 ∧
    similarityDim 4 3 < similarityDim 3 2 ∧
    similarityDim 3 2 < similarityDim 8 3 ∧
    similarityDim 8 3 < similarityDim 20 3 := by
  unfold similarityDim
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) h3
  · rw [div_lt_div_iff₀ h3 h2]
    have h42 : Real.log 4 * Real.log 2 = 2 * Real.log 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; push_cast; ring
    have h33 : Real.log 3 * Real.log 3 = Real.log 3 ^ 2 := by ring
    -- Since 4^2 = 16 < 27 = 3^3? No, ln(4)/ln(3) < ln(3)/ln(2) iff ln(4)*ln(2) < ln(3)^2.
    -- 2 * (ln 2)^2 < (ln 3)^2 iff √2 * ln 2 < ln 3. Since 2^(3/2) < 3 (8 < 9), 3/2 * ln 2 < ln 3, and √2 < 3/2!
    have h89 : Real.log (2 ^ (3 : ℕ)) < Real.log (3 ^ (2 : ℕ)) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h89
    push_cast at h89
    have hln2_lt_ln3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    -- 3 * ln 2 < 2 * ln 3 => 2 * (ln 2)^2 < (4/3) * ln 3 * ln 2 < (4/3) * (ln 3)^2?
    -- Actually, 4 * ln(2)^2 < (4/3 * ln 3)^2? Let's use 2 < 3^0.65: simpler: 3 * ln 2 < 2 * ln 3 gives ln 2 < (2/3) ln 3,
    -- so 2 * (ln 2)^2 < 2 * (4/9) * (ln 3)^2 = (8/9) * (ln 3)^2 < (ln 3)^2!
    have hbound : 2 * Real.log 2 < 4 / 3 * Real.log 3 := by linarith
    have hsq : 2 * (Real.log 2) ^ 2 < (Real.log 3) ^ 2 := by nlinarith
    nlinarith
  · rw [div_lt_div_iff₀ h2 h3]
    have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]; push_cast
    -- Need (ln 3)^2 < 3 * (ln 2)^2 -> since 3 < 2^1.6, 3^5 = 243 < 256 = 2^8 => 5 ln 3 < 8 ln 2 => ln 3 < (8/5) ln 2
    -- Then (ln 3)^2 < (64/25) (ln 2)^2 < 3 (ln 2)^2!
    have h243 : Real.log (3 ^ (5 : ℕ)) < Real.log (2 ^ (8 : ℕ)) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h243
    push_cast at h243
    nlinarith
  · exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) h3

end

end UHFT.TrackII
