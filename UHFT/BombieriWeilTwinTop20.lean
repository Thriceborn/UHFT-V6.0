import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace UHFT.BombieriWeilTwinTop20

noncomputable def bombieriCutoffL (nu1 : ℝ) : ℝ :=
  4 * Real.pi / (3 * nu1)

noncomputable def coerciveEnergy (lam_min norm_sq : ℝ) : ℝ :=
  lam_min * norm_sq

noncomputable def higgsVectorShift (xi : ℝ) : ℝ :=
  Real.sqrt (1 - xi)

noncomputable def higgsFermionShift (xi : ℝ) : ℝ :=
  (1 - 2 * xi) / Real.sqrt (1 - xi)

-- 1. Bombieri-Weil cutoff L* = 4 * pi / (3 * nu1) is strictly positive for nu1 > 0
theorem bombieri_cutoff_pos (nu1 : ℝ) (hnu : 0 < nu1) :
    0 < bombieriCutoffL nu1 := by
  unfold bombieriCutoffL
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

-- 2. Bombieri-Weil cutoff L* is strictly antitone in the spectral gap nu1 > 0
theorem bombieri_cutoff_antitone (nu1 nu2 : ℝ) (h1 : 0 < nu1) (hlt : nu1 < nu2) :
    bombieriCutoffL nu2 < bombieriCutoffL nu1 := by
  unfold bombieriCutoffL
  have hpi : 0 < Real.pi := Real.pi_pos
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)

-- 3. Coercive Bombieri-Weil quadratic form is strictly positive for lam_min > 0 and nonzero state
theorem bombieri_coercive_pos (lam_min norm_sq : ℝ)
    (hlam : 0 < lam_min) (hnorm : 0 < norm_sq) :
    0 < coerciveEnergy lam_min norm_sq := by
  unfold coerciveEnergy
  exact mul_pos hlam hnorm

-- 4. Twin-top vacuum misalignment xi = (v / f)^2 in (0, 1) suppresses vector Higgs coupling below 1
theorem twin_top_higgs_vector_suppression (xi : ℝ)
    (h0 : 0 < xi) (h1 : xi < 1) :
    0 < higgsVectorShift xi ∧ higgsVectorShift xi < 1 := by
  unfold higgsVectorShift
  refine ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

-- 5. At canonical twin-top mass 2,568.7 GeV and v = 246.22 GeV, fine-tuning ratio (v / m_T)^2 < 0.01
theorem twin_top_electroweak_naturalness_ratio :
    let v : ℝ := 246.22
    let m_T : ℝ := 2568.7
    (v / m_T) ^ 2 < 0.01 := by
  intro v m_T
  dsimp only [v, m_T]
  norm_num

-- 6. Exact product identity between Bombieri-Weil cutoff L* and spectral gap nu1
theorem bombieri_cutoff_gap_product (nu1 : ℝ) (hnu : nu1 ≠ 0) :
    3 * nu1 * bombieriCutoffL nu1 = 4 * Real.pi := by
  unfold bombieriCutoffL
  field_simp [hnu]

-- 7. Coercive Bombieri-Weil quadratic form is strictly increasing in state norm-squared for lam_min > 0
theorem bombieri_coercive_monotone_norm (lam_min norm1 norm2 : ℝ)
    (hlam : 0 < lam_min) (hlt : norm1 < norm2) :
    coerciveEnergy lam_min norm1 < coerciveEnergy lam_min norm2 := by
  unfold coerciveEnergy
  exact mul_lt_mul_of_pos_left hlt hlam

-- 8. Vector Higgs coupling modifier kappa_V = sqrt(1 - xi) is strictly decreasing in xi <= 1
theorem higgs_vector_shift_antitone (xi1 xi2 : ℝ)
    (hlt : xi1 < xi2) (h2 : xi2 ≤ 1) :
    higgsVectorShift xi2 < higgsVectorShift xi1 := by
  unfold higgsVectorShift
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

-- 9. For any misalignment 0 < xi < 1, fermion Higgs coupling shift is strictly below vector shift
theorem higgs_fermion_lt_vector_shift (xi : ℝ)
    (h0 : 0 < xi) (h1 : xi < 1) :
    higgsFermionShift xi < higgsVectorShift xi := by
  unfold higgsFermionShift higgsVectorShift
  have hpos : 0 < 1 - xi := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - xi) := Real.sqrt_pos.mpr hpos
  rw [div_lt_iff₀ hsqrt_pos, Real.mul_self_sqrt hpos.le]
  linarith

-- 10. At benchmark misalignment xi = 0.009, vector and fermion Higgs modifiers sit in their target windows
theorem twin_top_coupling_deviations_window :
    let xi : ℝ := 0.009
    (0.995 : ℝ) < higgsVectorShift xi ∧ higgsVectorShift xi < 0.996 ∧
      (0.986 : ℝ) < higgsFermionShift xi ∧ higgsFermionShift xi < 0.987 := by
  intro xi
  unfold higgsVectorShift higgsFermionShift
  dsimp only [xi]
  have h_lo : (0.995 : ℝ) < Real.sqrt (1 - 0.009) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.995)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h_mid : Real.sqrt (1 - 0.009) < 0.9955 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.9955)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h_hi : Real.sqrt (1 - 0.009) < 0.996 := by linarith
  have h_pos : 0 < Real.sqrt (1 - 0.009) := by linarith
  refine ⟨h_lo, h_hi, ?_, ?_⟩
  · rw [lt_div_iff₀ h_pos]
    nlinarith
  · rw [div_lt_iff₀ h_pos]
    nlinarith

-- 11. Coercive Bombieri-Weil quadratic form is strictly increasing in lam_min for norm_sq > 0
theorem bombieri_coercive_monotone_lam (lam1 lam2 norm_sq : ℝ)
    (hnorm : 0 < norm_sq) (hlt : lam1 < lam2) :
    coerciveEnergy lam1 norm_sq < coerciveEnergy lam2 norm_sq := by
  unfold coerciveEnergy
  exact mul_lt_mul_of_pos_right hlt hnorm

-- 12. For lam_min > 0, coercive quadratic energy vanishes if and only if norm_sq = 0
theorem bombieri_coercive_zero_iff (lam_min norm_sq : ℝ) (hlam : 0 < lam_min) :
    coerciveEnergy lam_min norm_sq = 0 ↔ norm_sq = 0 := by
  simp [coerciveEnergy, hlam.ne']

-- 13. At canonical spectral gap nu1 = 0.48586307, Bombieri-Weil cutoff L* lies in (8.621, 8.622)
theorem bombieri_cutoff_canonical_window :
    let nu1 : ℝ := 0.48586307
    (8.621 : ℝ) < bombieriCutoffL nu1 ∧ bombieriCutoffL nu1 < 8.622 := by
  intro nu1
  unfold bombieriCutoffL
  dsimp only [nu1]
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    nlinarith

-- 14. Exact squared vector Higgs coupling identity (kappa_V^2 = 1 - xi) for xi <= 1
theorem twin_top_vector_coupling_sq_exact (xi : ℝ) (hxi : xi ≤ 1) :
    (higgsVectorShift xi) ^ 2 = 1 - xi := by
  unfold higgsVectorShift
  exact Real.sq_sqrt (by linarith)

-- 15. Exact fermion-to-vector Higgs coupling ratio (kappa_f / kappa_V = (1 - 2 * xi) / (1 - xi))
theorem twin_top_coupling_ratio_exact (xi : ℝ) (hxi : xi < 1) :
    higgsFermionShift xi / higgsVectorShift xi = (1 - 2 * xi) / (1 - xi) := by
  unfold higgsFermionShift higgsVectorShift
  have hpos : 0 < 1 - xi := by linarith
  rw [div_div, ← sq, Real.sq_sqrt hpos.le]

-- 16. Coercive Bombieri-Weil quadratic form is non-negative for lam_min >= 0 and norm_sq >= 0
theorem bombieri_coercive_nonneg (lam_min norm_sq : ℝ)
    (hlam : 0 ≤ lam_min) (hnorm : 0 ≤ norm_sq) :
    0 ≤ coerciveEnergy lam_min norm_sq := by
  unfold coerciveEnergy
  exact mul_nonneg hlam hnorm

-- 17. Halving the spectral gap nu1 doubles the Bombieri-Weil cutoff L*
theorem bombieri_cutoff_half_gap_doubles (nu1 : ℝ) :
    bombieriCutoffL (nu1 / 2) = 2 * bombieriCutoffL nu1 := by
  unfold bombieriCutoffL
  by_cases hnu : nu1 = 0
  · subst hnu
    simp
  · field_simp [hnu]
    ring

-- 18. Fermion Higgs coupling modifier kappa_f remains strictly positive below xi = 1/2
theorem twin_top_fermion_coupling_pos (xi : ℝ) (hxi : xi < 1 / 2) :
    0 < higgsFermionShift xi := by
  unfold higgsFermionShift
  have h1 : 0 < 1 - xi := by linarith
  have h2 : 0 < 1 - 2 * xi := by linarith
  exact div_pos h2 (Real.sqrt_pos.mpr h1)

-- 19. Exact gap between vector and fermion Higgs coupling modifiers for xi < 1
theorem twin_top_vector_fermion_gap_exact (xi : ℝ) (hxi : xi < 1) :
    higgsVectorShift xi - higgsFermionShift xi = xi / Real.sqrt (1 - xi) := by
  unfold higgsVectorShift higgsFermionShift
  have hpos : 0 < 1 - xi := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - xi) := Real.sqrt_pos.mpr hpos
  have hsqrt_ne : Real.sqrt (1 - xi) ≠ 0 := hsqrt_pos.ne'
  rw [eq_div_iff hsqrt_ne, sub_mul, div_mul_cancel₀ _ hsqrt_ne, ← sq, Real.sq_sqrt hpos.le]
  ring

-- 20. Joint canonical consistency: C26(D3h) cutoff L* in (8.621, 8.622) and twin-top xi < 0.01
theorem bombieri_and_twin_top_canonical_closure :
    let nu1 : ℝ := 0.48586307
    let xi : ℝ := (246.22 / 2568.7) ^ 2
    (8.621 : ℝ) < bombieriCutoffL nu1 ∧ bombieriCutoffL nu1 < 8.622 ∧
      0 < xi ∧ xi < 0.01 ∧ 0 < higgsFermionShift xi := by
  intro nu1 xi
  obtain ⟨hcut_lo, hcut_hi⟩ := bombieri_cutoff_canonical_window
  dsimp only at hcut_lo hcut_hi
  dsimp only [nu1, xi]
  have hxi_pos : 0 < (246.22 / 2568.7 : ℝ) ^ 2 := by norm_num
  have hxi_lt : (246.22 / 2568.7 : ℝ) ^ 2 < 0.01 := by norm_num
  have hferm : 0 < higgsFermionShift ((246.22 / 2568.7 : ℝ) ^ 2) :=
    twin_top_fermion_coupling_pos _ (by linarith)
  exact ⟨hcut_lo, hcut_hi, hxi_pos, hxi_lt, hferm⟩

#print axioms bombieri_cutoff_pos
#print axioms bombieri_cutoff_antitone
#print axioms bombieri_coercive_pos
#print axioms twin_top_higgs_vector_suppression
#print axioms twin_top_electroweak_naturalness_ratio
#print axioms bombieri_cutoff_gap_product
#print axioms bombieri_coercive_monotone_norm
#print axioms higgs_vector_shift_antitone
#print axioms higgs_fermion_lt_vector_shift
#print axioms twin_top_coupling_deviations_window
#print axioms bombieri_coercive_monotone_lam
#print axioms bombieri_coercive_zero_iff
#print axioms bombieri_cutoff_canonical_window
#print axioms twin_top_vector_coupling_sq_exact
#print axioms twin_top_coupling_ratio_exact
#print axioms bombieri_coercive_nonneg
#print axioms bombieri_cutoff_half_gap_doubles
#print axioms twin_top_fermion_coupling_pos
#print axioms twin_top_vector_fermion_gap_exact
#print axioms bombieri_and_twin_top_canonical_closure

end UHFT.BombieriWeilTwinTop20
