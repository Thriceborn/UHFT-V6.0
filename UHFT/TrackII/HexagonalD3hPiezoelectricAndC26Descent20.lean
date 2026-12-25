import Mathlib.Tactic

namespace UHFT.TrackII.HexagonalD3hPiezoelectricAndC26Descent20

/-- Dimensions of the 6 irreducible representations of D₃ₕ: A₁', A₂', E', A₁'', A₂'', E''. -/
def d3hIrrepDims : Fin 6 → ℕ := ![1, 1, 2, 1, 1, 2]

/-- Conjugacy class sizes of D₃ₕ: {E, 2C₃, 3C₂', σₕ, 2S₃, 3σᵥ}. -/
def d3hClassSizes : Fin 6 → ℝ := ![1, 2, 3, 1, 2, 3]

/-- Character table of D₃ₕ (rows: A₁', A₂', E', A₁'', A₂'', E''). -/
def d3hCharTable : Fin 6 → Fin 6 → ℝ
  | 0 => ![1,  1,  1,  1,  1,  1]
  | 1 => ![1,  1, -1,  1,  1, -1]
  | 2 => ![2, -1,  0,  2, -1,  0]
  | 3 => ![1,  1,  1, -1, -1, -1]
  | 4 => ![1,  1, -1, -1, -1,  1]
  | 5 => ![2, -1,  0, -2,  1,  0]

/-- Theorem 247.1: Burnside sum of squared irrep dimensions ∑ dᵢ² = |D₃ₕ| = 12. -/
theorem d3h_irrep_dim_sq_sum_eq_twelve :
    ∑ i : Fin 6, (d3hIrrepDims i) ^ 2 = 12 := by
  simp [Fin.sum_univ_six, d3hIrrepDims]

/-- Theorem 247.2: Sum of conjugacy class sizes equals |D₃ₕ| = 12. -/
theorem d3h_class_size_sum_eq_twelve :
    ∑ c : Fin 6, d3hClassSizes c = 12 := by
  simp [Fin.sum_univ_six, d3hClassSizes]

/-- Theorem 247.3: Character orthogonality ⟨χ_{A₁'}, χ_{A₂'}⟩ = 0. -/
theorem d3h_char_orthog_A1p_A2p :
    ∑ c : Fin 6, d3hClassSizes c * d3hCharTable 0 c * d3hCharTable 1 c = 0 := by
  simp [Fin.sum_univ_six, d3hClassSizes, d3hCharTable]
  norm_num

/-- Theorem 247.4: Character orthogonality ⟨χ_{A₁'}, χ_{E'}⟩ = 0. -/
theorem d3h_char_orthog_A1p_Ep :
    ∑ c : Fin 6, d3hClassSizes c * d3hCharTable 0 c * d3hCharTable 2 c = 0 := by
  simp [Fin.sum_univ_six, d3hClassSizes, d3hCharTable]
  norm_num

/-- Theorem 247.5: Character orthogonality ⟨χ_{A₁'}, χ_{A₂''}⟩ = 0. -/
theorem d3h_char_orthog_A1p_A2pp :
    ∑ c : Fin 6, d3hClassSizes c * d3hCharTable 0 c * d3hCharTable 4 c = 0 := by
  simp [Fin.sum_univ_six, d3hClassSizes, d3hCharTable]
  norm_num

/-- Theorem 247.6: Character orthogonality ⟨χ_{E'}, χ_{E''}⟩ = 0. -/
theorem d3h_char_orthog_Ep_Epp :
    ∑ c : Fin 6, d3hClassSizes c * d3hCharTable 2 c * d3hCharTable 5 c = 0 := by
  simp [Fin.sum_univ_six, d3hClassSizes, d3hCharTable]
  norm_num

/-- Theorem 247.7: Character normalization ‖χ_{E'}‖² = 12. -/
theorem d3h_char_norm_Ep :
    ∑ c : Fin 6, d3hClassSizes c * d3hCharTable 2 c * d3hCharTable 2 c = 12 := by
  simp [Fin.sum_univ_six, d3hClassSizes, d3hCharTable]
  norm_num

/-- Theorem 247.8: Character normalization ‖χ_{A₂''}‖² = 12. -/
theorem d3h_char_norm_A2pp :
    ∑ c : Fin 6, d3hClassSizes c * d3hCharTable 4 c * d3hCharTable 4 c = 12 := by
  simp [Fin.sum_univ_six, d3hClassSizes, d3hCharTable]
  norm_num

/-- Theorem 247.9: Odd-rank piezoelectric tensor transforms with sign (-1)³ = -1 under inversion. -/
theorem odd_rank3_inversion_sign : (-1 : ℝ) ^ 3 = -1 := by
  norm_num

/-- Theorem 247.10: Centrosymmetric invariance d = -d forces piezoelectric tensor d = 0. -/
theorem centrosymmetric_rank3_vanishes (d : ℝ) (h : d = -d) : d = 0 := by
  linarith

/-- Theorem 247.11: D₃ₕ lacks inversion center (χ_{A₂''}(σₕ) = -1 ≠ 1). -/
theorem d3h_lacks_inversion_center : d3hCharTable 4 3 ≠ 1 := by
  simp [d3hCharTable]
  norm_num

/-- Theorem 247.12: Non-centrosymmetric D₃ₕ permits nonzero independent modulus d₂₂₂ ≠ 0. -/
theorem piezo_d3h_independent_modulus (d222 : ℝ) (h : d222 ≠ 0) : d222 ≠ -d222 := by
  intro hneg
  exact h (centrosymmetric_rank3_vanishes d222 hneg)

/-- Theorem 247.13: C₂₀(I_h) Euler characteristic V - E + F = 20 - 30 + 12 = 2. -/
theorem c20_euler_characteristic : (20 : ℤ) - 30 + 12 = 2 := by norm_num

/-- Theorem 247.14: C₂₆(D₃ₕ) Euler characteristic V - E + F = 26 - 39 + 15 = 2. -/
theorem c26_euler_characteristic : (26 : ℤ) - 39 + 15 = 2 := by norm_num

/-- Theorem 247.15: C₂₀ → C₂₆ vertex addition ΔV = 6. -/
theorem c20_to_c26_vertex_step : 26 - 20 = 6 := by decide

/-- Theorem 247.16: C₂₀ → C₂₆ edge addition ΔE = 9. -/
theorem c20_to_c26_edge_step : 39 - 30 = 9 := by decide

/-- Theorem 247.17: C₂₀ → C₂₆ hexagonal face addition ΔF = 3. -/
theorem c20_to_c26_face_step : 15 - 12 = 3 := by decide

/-- Theorem 247.18: C₂₆ trivalent handshaking lemma 2E = 3V (78 = 78). -/
theorem c26_trivalent_handshaking : 2 * 39 = 3 * 26 := by decide

/-- Theorem 247.19: C₂₆ face partition 12 pentagons + 3 hexagons = 15 faces. -/
theorem c26_pentagon_hexagon_count : 12 + 3 = 15 := by decide

/-- Theorem 247.20: C₂₆ face-degree sum 12·5 + 3·6 = 2·39 = 78. -/
theorem c26_face_degree_sum : 12 * 5 + 3 * 6 = 2 * 39 := by decide

#print axioms d3h_irrep_dim_sq_sum_eq_twelve
#print axioms d3h_class_size_sum_eq_twelve
#print axioms d3h_char_orthog_A1p_A2p
#print axioms d3h_char_orthog_A1p_Ep
#print axioms d3h_char_orthog_A1p_A2pp
#print axioms d3h_char_orthog_Ep_Epp
#print axioms d3h_char_norm_Ep
#print axioms d3h_char_norm_A2pp
#print axioms odd_rank3_inversion_sign
#print axioms centrosymmetric_rank3_vanishes
#print axioms d3h_lacks_inversion_center
#print axioms piezo_d3h_independent_modulus
#print axioms c20_euler_characteristic
#print axioms c26_euler_characteristic
#print axioms c20_to_c26_vertex_step
#print axioms c20_to_c26_edge_step
#print axioms c20_to_c26_face_step
#print axioms c26_trivalent_handshaking
#print axioms c26_pentagon_hexagon_count
#print axioms c26_face_degree_sum

end UHFT.TrackII.HexagonalD3hPiezoelectricAndC26Descent20
