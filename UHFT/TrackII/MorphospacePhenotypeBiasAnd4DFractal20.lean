import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace UHFT.TrackII
noncomputable section

/-- Self-similar Moran fractal dimension D = -ln N / ln r. -/
def moranDimension (r : ℝ) (N : ℕ) : ℝ := -Real.log (N : ℝ) / Real.log r

/-- Box-counting dimension estimate ln N(ε) / ln(1/ε). -/
def boxCountingDim (N eps : ℝ) : ℝ := Real.log N / Real.log (1 / eps)

/-- Generalized Rényi multifractal dimension D_q. -/
def renyiEntropyDim (q : ℝ) (sumP : ℝ) (eps : ℝ) : ℝ := (1 / (q - 1)) * Real.log sumP / Real.log eps

/-- Random-walk spectral dimension d_s = 2 α. -/
def spectralDimension (alpha : ℝ) : ℝ := 2 * alpha

/-- Fraction of genotype space occupied by a phenotype (phenotype bias). -/
def phenotypeBiasRatio (neutralVolume fullVolume : ℝ) : ℝ := neutralVolume / fullVolume

/-- Canonical Cantor ternary set dimension ln 2 / ln 3. -/
def cantorSetDim : ℝ := Real.log 2 / Real.log 3

/-- Sierpiński carpet dimension ln 8 / ln 3. -/
def sierpinskiCarpetDim : ℝ := Real.log 8 / Real.log 3

/-- Menger sponge dimension ln 20 / ln 3. -/
def mengerSpongeDim : ℝ := Real.log 20 / Real.log 3

/-- 4D hyperbox volume in (Space, Time, Scale, Cognition/Morphospace). -/
def fourDMorphospaceHypervolume (a1 a2 a3 a4 : ℝ) : ℝ := a1 * a2 * a3 * a4

theorem moran_dimension_pos {r : ℝ} {N : ℕ} (hr0 : 0 < r) (hr1 : r < 1) (hN : 2 ≤ N) :
    0 < moranDimension r N := by
  unfold moranDimension
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogr : Real.log r < 0 := Real.log_neg hr0 hr1
  exact div_pos_of_neg_of_neg (by linarith) hlogr

theorem moran_cantor_eq : moranDimension (1 / 3) 2 = cantorSetDim := by
  unfold moranDimension cantorSetDim
  rw [one_div, Real.log_inv]
  push_cast
  ring

theorem moran_sierpinski_carpet_eq : moranDimension (1 / 3) 8 = sierpinskiCarpetDim := by
  unfold moranDimension sierpinskiCarpetDim
  rw [one_div, Real.log_inv]
  push_cast
  ring

theorem moran_menger_sponge_eq : moranDimension (1 / 3) 20 = mengerSpongeDim := by
  unfold moranDimension mengerSpongeDim
  rw [one_div, Real.log_inv]
  push_cast
  ring

theorem cantor_dim_in_unit_interval :
    0 < cantorSetDim ∧ cantorSetDim < 1 := by
  unfold cantorSetDim
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨div_pos h2 h3, (div_lt_one h3).mpr h23⟩

theorem sierpinski_carpet_dim_between_one_and_two :
    1 < sierpinskiCarpetDim ∧ sierpinskiCarpetDim < 2 := by
  unfold sierpinskiCarpetDim
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h38 : Real.log 3 < Real.log 8 := Real.log_lt_log (by norm_num) (by norm_num)
  have h89 : Real.log 8 < Real.log (3 ^ 2) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h89
  push_cast at h89
  exact ⟨(one_lt_div h3).mpr h38, (div_lt_iff₀ h3).mpr (by linarith)⟩

theorem menger_sponge_dim_between_two_and_three :
    2 < mengerSpongeDim ∧ mengerSpongeDim < 3 := by
  unfold mengerSpongeDim
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h9_20 : Real.log (3 ^ 2) < Real.log 20 := Real.log_lt_log (by norm_num) (by norm_num)
  have h20_27 : Real.log 20 < Real.log (3 ^ 3) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h9_20 h20_27
  push_cast at h9_20 h20_27
  exact ⟨(lt_div_iff₀ h3).mpr (by linarith), (div_lt_iff₀ h3).mpr (by linarith)⟩

theorem box_counting_dim_pos {N eps : ℝ} (hN : 1 < N) (he0 : 0 < eps) (he1 : eps < 1) :
    0 < boxCountingDim N eps := by
  unfold boxCountingDim
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hlogE : 0 < Real.log (1 / eps) := Real.log_pos ((one_lt_div he0).mpr he1)
  exact div_pos hlogN hlogE

theorem box_counting_dim_monotone_N {N1 N2 eps : ℝ}
    (h1 : 0 < N1) (h12 : N1 < N2) (he0 : 0 < eps) (he1 : eps < 1) :
    boxCountingDim N1 eps < boxCountingDim N2 eps := by
  unfold boxCountingDim
  have hlogE : 0 < Real.log (1 / eps) := Real.log_pos ((one_lt_div he0).mpr he1)
  exact div_lt_div_of_pos_right (Real.log_lt_log h1 h12) hlogE

theorem spectral_dimension_classical_3d : spectralDimension (3 / 2) = 3 := by
  norm_num [spectralDimension]

theorem spectral_dimension_alexander_orbach : spectralDimension (2 / 3) = 4 / 3 := by
  norm_num [spectralDimension]

theorem phenotype_bias_bounded {vFull vPhen : ℝ} (hF : 0 < vFull) (h0 : 0 ≤ vPhen) (hle : vPhen ≤ vFull) :
    0 ≤ phenotypeBiasRatio vPhen vFull ∧ phenotypeBiasRatio vPhen vFull ≤ 1 := by
  unfold phenotypeBiasRatio
  exact ⟨div_nonneg h0 (le_of_lt hF), (div_le_one hF).mpr hle⟩

theorem phenotype_bias_dominance {v1 v2 vFull : ℝ} (hF : 0 < vFull) (h12 : v1 < v2) :
    phenotypeBiasRatio v1 vFull < phenotypeBiasRatio v2 vFull := by
  unfold phenotypeBiasRatio
  exact div_lt_div_of_pos_right h12 hF

theorem morphospace_4d_volume_pos {a1 a2 a3 a4 : ℝ}
    (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3) (h4 : 0 < a4) :
    0 < fourDMorphospaceHypervolume a1 a2 a3 a4 := by
  unfold fourDMorphospaceHypervolume
  positivity

theorem morphospace_4d_volume_scales_quartic (a1 a2 a3 a4 s : ℝ) :
    fourDMorphospaceHypervolume (s * a1) (s * a2) (s * a3) (s * a4) =
    s ^ 4 * fourDMorphospaceHypervolume a1 a2 a3 a4 := by
  unfold fourDMorphospaceHypervolume
  ring

theorem morphospace_constraint_reduces_volume {a1 a2 a3 a4 a4' : ℝ}
    (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3) (h4 : a4' < a4) :
    fourDMorphospaceHypervolume a1 a2 a3 a4' < fourDMorphospaceHypervolume a1 a2 a3 a4 := by
  unfold fourDMorphospaceHypervolume
  nlinarith [mul_pos (mul_pos h1 h2) h3]

theorem moran_dimension_strictly_increasing_in_N {r : ℝ} {N1 N2 : ℕ}
    (hr0 : 0 < r) (hr1 : r < 1) (h1 : 1 ≤ N1) (h12 : N1 < N2) :
    moranDimension r N1 < moranDimension r N2 := by
  unfold moranDimension
  have hlogr : Real.log r < 0 := Real.log_neg hr0 hr1
  have hN1 : (0 : ℝ) < (N1 : ℝ) := by exact_mod_cast (by omega : 0 < N1)
  have hN12 : (N1 : ℝ) < (N2 : ℝ) := by exact_mod_cast h12
  have hlog : Real.log (N1 : ℝ) < Real.log (N2 : ℝ) := Real.log_lt_log hN1 hN12
  have hneg : -Real.log (N2 : ℝ) < -Real.log (N1 : ℝ) := by linarith
  exact mul_lt_mul_of_neg_right hneg (inv_lt_zero.mpr hlogr)

theorem moran_dimension_4d_embedding_bound {r : ℝ} {N : ℕ}
    (hr0 : 0 < r) (hr1 : r < 1) (hN : 1 ≤ N) (hsub : (N : ℝ) * r ^ 4 ≤ 1) :
    moranDimension r N ≤ 4 := by
  unfold moranDimension
  have hlogr : Real.log r < 0 := Real.log_neg hr0 hr1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmul_pos : 0 < (N : ℝ) * r ^ 4 := by positivity
  have hlog_le : Real.log ((N : ℝ) * r ^ 4) ≤ 0 := Real.log_nonpos (le_of_lt hmul_pos) hsub
  rw [Real.log_mul (ne_of_gt hNpos) (pow_ne_zero 4 (ne_of_gt hr0)), Real.log_pow] at hlog_le
  push_cast at hlog_le
  have h1 : -Real.log (N : ℝ) ≥ 4 * Real.log r := by linarith
  exact (div_le_iff_of_neg hlogr).mpr h1

theorem renyi_dim_zero_recovers_box_counting {sumP eps : ℝ} (hP : 1 < sumP) (he0 : 0 < eps) (he1 : eps < 1) :
    renyiEntropyDim 0 sumP eps = boxCountingDim sumP eps := by
  unfold renyiEntropyDim boxCountingDim
  rw [one_div, one_div eps, Real.log_inv]
  ring

theorem cognition_morphospace_basal_agency_nonneg {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    0 ≤ a * c := by
  exact mul_nonneg ha hc

end
end UHFT.TrackII
