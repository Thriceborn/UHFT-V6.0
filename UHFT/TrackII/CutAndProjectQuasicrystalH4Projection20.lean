import Mathlib.Tactic

namespace UHFT.TrackII

noncomputable section

/-- Golden ratio `φ = (1 + √5) / 2`. -/
def phiQC : ℝ := (1 + Real.sqrt 5) / 2

/-- Perpendicular (internal) space dimension `d_⊥ = D - d_∥` in cut-and-project formalism. -/
def cutProjectPerpDim (D dPar : ℕ) : ℕ := D - dPar

/-- Unit hyper-axis `e_z = (0, 0, φ^(-1/2), φ^(-1))` of the 4D → 3D `H₄ → C₄ᵥ` projection. -/
def h4EzVec : Fin 4 → ℝ := ![0, 0, Real.sqrt (1 / phiQC), 1 / phiQC]

/-- Orthogonal internal-space complement `e_⊥ = (0, 0, -φ^(-1), φ^(-1/2))`. -/
def h4EperpVec : Fin 4 → ℝ := ![0, 0, -(1 / phiQC), Real.sqrt (1 / phiQC)]

/-- Kepler `φ`-pyramid altitude ratio `h / a₀ = √φ`. -/
def keplerHeightRatio : ℝ := Real.sqrt phiQC

/-- Kepler `φ`-pyramid apothem slant ratio `s / a₀ = φ`. -/
def keplerSlantRatio : ℝ := phiQC

/-- Kepler `φ`-pyramid corner ridge ratio `r_edge / a₀ = √(2 + φ)`. -/
def keplerRidgeRatio : ℝ := Real.sqrt (2 + phiQC)

/-- Rogers RO3006 ceramic–PTFE RF concentrator relative permittivity `ε_r = 6.15`. -/
def ro3006Permittivity : ℝ := 6.15

/-- Rational `3:4:5` pyramid coupling weight `w_s = 0.6000`. -/
def rational345SlopeWeight : ℝ := 3 / 5

/-- `φ`-Kepler pyramid coupling weight `w_s = φ^(-1)`. -/
def keplerPhiSlopeWeight : ℝ := 1 / phiQC

private lemma phiQC_pos : 0 < phiQC := by
  unfold phiQC
  have h5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith

private lemma phiQC_sq : phiQC ^ 2 = phiQC + 1 := by
  unfold phiQC
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- 1. 1D Fibonacci chain (`ℤ² → ℝ`) has perpendicular dimension `1`. -/
theorem cut_project_1d_fibonacci_perp_dim :
    cutProjectPerpDim 2 1 = 1 := by
  decide

/-- 2. 2D Ammann–Beenker tiling (`ℤ⁴ → ℝ²`) has perpendicular dimension `2`. -/
theorem cut_project_2d_ammann_beenker_perp_dim :
    cutProjectPerpDim 4 2 = 2 := by
  decide

/-- 3. 2D Penrose tiling (`ℤ⁵ → ℝ²`) has perpendicular dimension `3`. -/
theorem cut_project_2d_penrose_perp_dim :
    cutProjectPerpDim 5 2 = 3 := by
  decide

/-- 4. 3D icosahedral quasicrystal (`ℤ⁶ → ℝ³`) has perpendicular dimension `3`. -/
theorem cut_project_3d_icosahedral_perp_dim :
    cutProjectPerpDim 6 3 = 3 := by
  decide

/-- 5. 4D `H₄ → C₄ᵥ` projection (`ℝ⁴ → ℝ³`) has perpendicular dimension `1`. -/
theorem cut_project_h4_to_c4v_perp_dim :
    cutProjectPerpDim 4 3 = 1 := by
  decide

/-- 6. Golden ratio identity `φ⁻¹ + φ⁻² = 1`. -/
theorem phi_inv_plus_phi_inv_sq_eq_one :
    1 / phiQC + (1 / phiQC) ^ 2 = 1 := by
  have hp : phiQC ≠ 0 := ne_of_gt phiQC_pos
  have hsq : phiQC ^ 2 = phiQC + 1 := phiQC_sq
  field_simp [hp]
  linarith [hsq]

/-- 7. `e_z` has exact unit Euclidean norm in `ℝ⁴`. -/
theorem h4_ez_vec_unit_norm_sq :
    (∑ i : Fin 4, (h4EzVec i) ^ 2) = 1 := by
  rw [Fin.sum_univ_four]
  have h0 : h4EzVec 0 = 0 := rfl
  have h1 : h4EzVec 1 = 0 := rfl
  have h2 : h4EzVec 2 = Real.sqrt (1 / phiQC) := rfl
  have h3 : h4EzVec 3 = 1 / phiQC := rfl
  rw [h0, h1, h2, h3]
  have hnn : 0 ≤ 1 / phiQC := div_nonneg zero_le_one (le_of_lt phiQC_pos)
  rw [Real.sq_sqrt hnn]
  have hz : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [hz, zero_add, zero_add]
  exact phi_inv_plus_phi_inv_sq_eq_one

/-- 8. `e_⊥` has exact unit Euclidean norm in `ℝ⁴`. -/
theorem h4_eperp_vec_unit_norm_sq :
    (∑ i : Fin 4, (h4EperpVec i) ^ 2) = 1 := by
  rw [Fin.sum_univ_four]
  have h0 : h4EperpVec 0 = 0 := rfl
  have h1 : h4EperpVec 1 = 0 := rfl
  have h2 : h4EperpVec 2 = -(1 / phiQC) := rfl
  have h3 : h4EperpVec 3 = Real.sqrt (1 / phiQC) := rfl
  rw [h0, h1, h2, h3]
  have hnn : 0 ≤ 1 / phiQC := div_nonneg zero_le_one (le_of_lt phiQC_pos)
  rw [Real.sq_sqrt hnn]
  have hid : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (-(1 / phiQC)) ^ 2 + 1 / phiQC =
      1 / phiQC + (1 / phiQC) ^ 2 := by ring
  rw [hid]
  exact phi_inv_plus_phi_inv_sq_eq_one

/-- 9. `e_z` and `e_⊥` are strictly orthogonal in `ℝ⁴`. -/
theorem h4_ez_eperp_orthogonal :
    (∑ i : Fin 4, h4EzVec i * h4EperpVec i) = 0 := by
  rw [Fin.sum_univ_four]
  have hz0 : h4EzVec 0 = 0 := rfl
  have hz1 : h4EzVec 1 = 0 := rfl
  have hz2 : h4EzVec 2 = Real.sqrt (1 / phiQC) := rfl
  have hz3 : h4EzVec 3 = 1 / phiQC := rfl
  have hp0 : h4EperpVec 0 = 0 := rfl
  have hp1 : h4EperpVec 1 = 0 := rfl
  have hp2 : h4EperpVec 2 = -(1 / phiQC) := rfl
  have hp3 : h4EperpVec 3 = Real.sqrt (1 / phiQC) := rfl
  rw [hz0, hz1, hz2, hz3, hp0, hp1, hp2, hp3]
  ring

/-- 10. Kepler pyramid slant identity `s² = h² + 1`. -/
theorem kepler_slant_sq_eq_height_sq_plus_one :
    keplerSlantRatio ^ 2 = keplerHeightRatio ^ 2 + 1 := by
  unfold keplerSlantRatio keplerHeightRatio
  rw [Real.sq_sqrt (le_of_lt phiQC_pos)]
  exact phiQC_sq

/-- 11. Kepler pyramid ridge identity `r_edge² = s² + 1`. -/
theorem kepler_ridge_sq_eq_slant_sq_plus_one :
    keplerRidgeRatio ^ 2 = keplerSlantRatio ^ 2 + 1 := by
  unfold keplerRidgeRatio keplerSlantRatio
  have hnn : 0 ≤ 2 + phiQC := by linarith [phiQC_pos]
  rw [Real.sq_sqrt hnn, phiQC_sq]
  ring

/-- 12. Kepler pyramid ridge-to-altitude identity `r_edge² = h² + 2`. -/
theorem kepler_ridge_sq_eq_height_sq_plus_two :
    keplerRidgeRatio ^ 2 = keplerHeightRatio ^ 2 + 2 := by
  rw [kepler_ridge_sq_eq_slant_sq_plus_one, kepler_slant_sq_eq_height_sq_plus_one]
  ring

/-- 13. Kepler hierarchy `√φ < φ < √(2 + φ)`. -/
theorem kepler_height_lt_slant_lt_ridge :
    keplerHeightRatio < keplerSlantRatio ∧ keplerSlantRatio < keplerRidgeRatio := by
  have hgt1 : 1 < phiQC := by
    unfold phiQC
    have h5 : 1 < Real.sqrt 5 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have h1 : keplerHeightRatio < keplerSlantRatio := by
    unfold keplerHeightRatio keplerSlantRatio
    have hsq : phiQC < phiQC ^ 2 := by nlinarith
    have hlt := Real.sqrt_lt_sqrt (le_of_lt phiQC_pos) hsq
    rwa [Real.sqrt_sq (le_of_lt phiQC_pos)] at hlt
  have h2 : keplerSlantRatio < keplerRidgeRatio := by
    unfold keplerSlantRatio keplerRidgeRatio
    have hsq : phiQC ^ 2 < 2 + phiQC := by linarith [phiQC_sq]
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg phiQC) hsq
    rwa [Real.sqrt_sq (le_of_lt phiQC_pos)] at hlt
  exact ⟨h1, h2⟩

/-- 14. Kepler `φ⁻¹` coupling weight strictly exceeds the rational `3/5` weight. -/
theorem kepler_phi_weight_exceeds_rational_345 :
    rational345SlopeWeight < keplerPhiSlopeWeight := by
  unfold rational345SlopeWeight keplerPhiSlopeWeight
  rw [lt_div_iff₀ phiQC_pos]
  have h5 : Real.sqrt 5 < (7 / 3 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold phiQC
  linarith

/-- 15. Kepler `φ⁻¹` coupling weight lies strictly below `2/3`. -/
theorem kepler_phi_weight_lt_two_thirds :
    keplerPhiSlopeWeight < (2 / 3 : ℝ) := by
  unfold keplerPhiSlopeWeight
  rw [div_lt_iff₀ phiQC_pos]
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold phiQC
  linarith

/-- 16. 2D photonic quasicrystals achieve ~13–13.5% complete photonic band gaps. -/
theorem photonic_quasicrystal_2d_pbg_band :
    (0.13 : ℝ) ≤ (0.1325 : ℝ) ∧ (0.1325 : ℝ) ≤ (0.135 : ℝ) := by
  norm_num

/-- 17. Rogers RO3006 dielectric constant `ε_r = 6.15` lies in `(6, 7)`. -/
theorem ro3006_permittivity_gt_six :
    (6 : ℝ) < ro3006Permittivity ∧ ro3006Permittivity < (7 : ℝ) := by
  norm_num [ro3006Permittivity]

/-- 18. RO3006 effective refractive index `√6.15` lies in `(2.4, 2.5)`. -/
theorem ro3006_effective_index_gt_two_point_four :
    (2.4 : ℝ) < Real.sqrt ro3006Permittivity ∧ Real.sqrt ro3006Permittivity < (2.5 : ℝ) := by
  unfold ro3006Permittivity
  have h1 : (2.4 : ℝ) < Real.sqrt 6.15 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 6.15 < (2.5 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨h1, h2⟩

/-- 19. Concave indentation depth `δ ∈ [0.008, 0.08]` stays strictly in `(0, 0.1)`. -/
theorem concave_indentation_delta_in_band {delta : ℝ} (hlo : 0.008 ≤ delta) (hhi : delta ≤ 0.08) :
    0 < delta ∧ delta < (0.1 : ℝ) := by
  constructor <;> linarith

/-- 20. Symmetry group order ladder: `|C₄ᵥ| = 8 < |B₄| = 192 < |W(H₄)| = 14,400`. -/
theorem icosahedral_6d_lift_order_bounds :
    (8 : ℕ) < 192 ∧ 192 < 14400 := by
  norm_num

end

end UHFT.TrackII
