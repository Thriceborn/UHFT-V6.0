import Mathlib.Tactic

namespace UHFT.TrackII
noncomputable section

/-- Order of the chiral trigonal point group D₃ (crystal class 32). -/
def d3Order : ℕ := 6

/-- Order of the dihedral-hexagonal point group D₃h of C₂₆. -/
def d3hOrder : ℕ := 12

/-- Longitudinal piezoelectric coefficient d₁₁ ≈ 2.31 pC/N in α-quartz. -/
def alphaQuartzD11 : ℝ := 2.31

/-- Shear piezoelectric coefficient d₁₄ ≈ -0.67 pC/N in α-quartz. -/
def alphaQuartzD14 : ℝ := -0.67

/-- Lattice constant a = 4.913 Å of α-quartz. -/
def quartzA_angstrom : ℝ := 4.913

/-- Lattice constant c = 5.405 Å of α-quartz. -/
def quartzC_angstrom : ℝ := 5.405

/-- α → β quartz phase transition temperature T_c = 846 K (573 °C). -/
def quartzCurieTempK : ℝ := 846

/-- Voigt 3×6 piezoelectric matrix for D₃ symmetry. -/
def d3PiezoTensor (d11 d14 : ℝ) (i : Fin 3) (j : Fin 6) : ℝ :=
  match i, j with
  | 0, 0 => d11
  | 0, 1 => -d11
  | 0, 3 => d14
  | 1, 4 => -d14
  | 1, 5 => -2 * d11
  | _, _ => 0

/-- c/a lattice ratio. -/
def trigonalCOverA (a c : ℝ) : ℝ := c / a

/-- Converse piezoelectric strain S = d * E. -/
def inversePiezoStrain (d E : ℝ) : ℝ := d * E

theorem d3_is_index2_subgroup_of_d3h : d3hOrder = 2 * d3Order := by
  decide

theorem d3_order_eq_six : d3Order = 6 := by
  rfl

theorem d3_piezo_d12_neg_d11 (d11 d14 : ℝ) :
    d3PiezoTensor d11 d14 0 1 = -d11 := by
  rfl

theorem d3_piezo_d13_zero (d11 d14 : ℝ) :
    d3PiezoTensor d11 d14 0 2 = 0 := by
  rfl

theorem d3_piezo_d15_zero (d11 d14 : ℝ) :
    d3PiezoTensor d11 d14 0 4 = 0 := by
  rfl

theorem d3_piezo_d16_zero (d11 d14 : ℝ) :
    d3PiezoTensor d11 d14 0 5 = 0 := by
  rfl

theorem d3_piezo_d25_neg_d14 (d11 d14 : ℝ) :
    d3PiezoTensor d11 d14 1 4 = -d14 := by
  rfl

theorem d3_piezo_d26_neg_two_d11 (d11 d14 : ℝ) :
    d3PiezoTensor d11 d14 1 5 = -2 * d11 := by
  rfl

theorem d3_piezo_row3_vanishes (d11 d14 : ℝ) (j : Fin 6) :
    d3PiezoTensor d11 d14 2 j = 0 := by
  fin_cases j <;> rfl

theorem d3_piezo_trace_x_y_cancels (d11 d14 : ℝ) :
    d3PiezoTensor d11 d14 0 0 + d3PiezoTensor d11 d14 0 1 = 0 := by
  simp [d3PiezoTensor]

theorem d6_beta_quartz_kills_d11 (d14 : ℝ) :
    d3PiezoTensor 0 d14 0 0 = 0 ∧ d3PiezoTensor 0 d14 1 5 = 0 := by
  simp [d3PiezoTensor]

theorem alpha_quartz_d11_gt_abs_d14 :
    |alphaQuartzD14| < alphaQuartzD11 := by
  norm_num [alphaQuartzD14, alphaQuartzD11]

theorem alpha_quartz_enantiomorph_sign_flip (d11 d14 : ℝ) (i : Fin 3) (j : Fin 6) :
    d3PiezoTensor (-d11) (-d14) i j = -d3PiezoTensor d11 d14 i j := by
  fin_cases i <;> fin_cases j <;> simp [d3PiezoTensor] <;> ring

theorem alpha_quartz_c_over_a_gt_one :
    (1.10 : ℝ) < trigonalCOverA quartzA_angstrom quartzC_angstrom ∧
    trigonalCOverA quartzA_angstrom quartzC_angstrom < (1.11 : ℝ) := by
  norm_num [trigonalCOverA, quartzA_angstrom, quartzC_angstrom]

theorem alpha_quartz_room_temp_below_curie : (300 : ℝ) < quartzCurieTempK := by
  norm_num [quartzCurieTempK]

theorem alpha_quartz_curie_margin_gt_500K : (500 : ℝ) < quartzCurieTempK - 300 := by
  norm_num [quartzCurieTempK]

theorem inverse_piezo_strain_linear (d E1 E2 : ℝ) :
    inversePiezoStrain d (E1 + E2) = inversePiezoStrain d E1 + inversePiezoStrain d E2 := by
  unfold inversePiezoStrain
  ring

theorem inverse_piezo_strain_antisymmetric_enantiomorph (d E : ℝ) :
    inversePiezoStrain (-d) E = -inversePiezoStrain d E := by
  unfold inversePiezoStrain
  ring

theorem d3_piezo_two_independent_constants (d11 d14 d11' d14' : ℝ)
    (h1 : d3PiezoTensor d11 d14 0 0 = d3PiezoTensor d11' d14' 0 0)
    (h2 : d3PiezoTensor d11 d14 0 3 = d3PiezoTensor d11' d14' 0 3) :
    d11 = d11' ∧ d14 = d14' := by
  exact ⟨h1, h2⟩

theorem d3_piezo_zero_hydrostatic_polarization (d11 d14 p : ℝ) :
    (d3PiezoTensor d11 d14 0 0 + d3PiezoTensor d11 d14 0 1 + d3PiezoTensor d11 d14 0 2) * p = 0 := by
  simp [d3PiezoTensor]

end
end UHFT.TrackII
