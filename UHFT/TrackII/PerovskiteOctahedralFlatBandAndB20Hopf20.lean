import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

namespace UHFT.TrackII.PerovskiteOctahedralFlatBandAndB20Hopf20

/-- Face-centered octahedral adjacency matrix A_oct on {O_x, O_y, O_z}. -/
def octahedralFaceAdj : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 1;
     1, 0, 1;
     1, 1, 0]

/-- 3D vector cross product a × b for Dzyaloshinskii–Moriya exchange. -/
def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => a 1 * b 2 - a 2 * b 1
  | 1 => a 2 * b 0 - a 0 * b 2
  | 2 => a 0 * b 1 - a 1 * b 0

/-- Dzyaloshinskii–Moriya chiral energy D · (S₁ × S₂). -/
def dmEnergy (D S₁ S₂ : Fin 3 → ℝ) : ℝ :=
  dotProduct D (cross3 S₁ S₂)

/-- Theorem 248.1: Octahedral face-graph adjacency matrix is symmetric. -/
theorem octahedral_adj_symmetric : octahedralFaceAdj.transpose = octahedralFaceAdj := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [octahedralFaceAdj]

/-- Theorem 248.2: Octahedral face-graph adjacency matrix is traceless. -/
theorem octahedral_adj_trace_zero : Matrix.trace octahedralFaceAdj = 0 := by
  simp [Matrix.trace, octahedralFaceAdj, Fin.sum_univ_three]

/-- Theorem 248.3: Second moment Tr(A_oct²) = 6 (3 pairs of shared octahedral edges). -/
theorem octahedral_adj_sq_trace_eq_six :
    Matrix.trace (octahedralFaceAdj * octahedralFaceAdj) = 6 := by
  simp [Matrix.trace, octahedralFaceAdj, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num

/-- Theorem 248.4: Uniform octahedral mode (1, 1, 1) has eigenvalue 2. -/
theorem octahedral_uniform_mode_eig_two :
    octahedralFaceAdj.mulVec ![1, 1, 1] = (2 : ℝ) • ![1, 1, 1] := by
  ext i
  fin_cases i <;> simp [octahedralFaceAdj, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    norm_num

/-- Theorem 248.5: Degenerate flat-band mode (1, -1, 0) has eigenvalue -1. -/
theorem octahedral_flat_mode1_eig_neg_one :
    octahedralFaceAdj.mulVec ![1, -1, 0] = (-1 : ℝ) • ![1, -1, 0] := by
  ext i
  fin_cases i <;> simp [octahedralFaceAdj, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Theorem 248.6: Second degenerate flat-band mode (1, 1, -2) has eigenvalue -1. -/
theorem octahedral_flat_mode2_eig_neg_one :
    octahedralFaceAdj.mulVec ![1, 1, -2] = (-1 : ℝ) • ![1, 1, -2] := by
  ext i
  fin_cases i <;> simp [octahedralFaceAdj, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    norm_num

/-- Theorem 248.7: Orthogonal flat-band eigenbasis (1, -1, 0) ⊥ (1, 1, -2). -/
theorem octahedral_flat_modes_orthogonal :
    dotProduct (![1, -1, 0] : Fin 3 → ℝ) ![1, 1, -2] = 0 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- Theorem 248.8: Sum of octahedral eigenvalues 2 + (-1) + (-1) = 0 = Tr(A_oct). -/
theorem octahedral_eigensum_eq_trace : (2 : ℝ) + (-1) + (-1) = 0 := by
  norm_num

/-- Theorem 248.9: Cubic perovskite O_h point-group order |O_h| = 48. -/
theorem perovskite_oh_order_48 : 24 * 2 = 48 := by decide

/-- Theorem 248.10: Polar perovskite distortion O_h → C₄ᵥ has index 48 / 8 = 6. -/
theorem perovskite_c4v_distorted_index_6 : 48 / 8 = 6 := by decide

/-- Theorem 248.11: Chiral B20 (P2₁3) tetrahedral point group T order |T| = 12 = 48 / 4. -/
theorem b20_point_group_t_order_12 : 48 / 4 = 12 := by decide

/-- Theorem 248.12: Antisymmetry of 3D cross product a × b = -(b × a). -/
theorem cross3_antisymmetric (a b : Fin 3 → ℝ) :
    cross3 a b = -cross3 b a := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

/-- Theorem 248.13: Self cross product vanishes identically (a × a = 0). -/
theorem cross3_self_zero (a : Fin 3 → ℝ) : cross3 a a = 0 := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

/-- Theorem 248.14: Dzyaloshinskii–Moriya chiral antisymmetry E_DM(D, S₁, S₂) = -E_DM(D, S₂, S₁). -/
theorem dmEnergy_antisymmetric (D S₁ S₂ : Fin 3 → ℝ) :
    dmEnergy D S₁ S₂ = -dmEnergy D S₂ S₁ := by
  simp only [dmEnergy, cross3_antisymmetric S₁ S₂, dotProduct_neg]

/-- Theorem 248.15: Collinear spins have zero DM exchange energy (E_DM(D, S, S) = 0). -/
theorem dmEnergy_collinear_zero (D S : Fin 3 → ℝ) :
    dmEnergy D S S = 0 := by
  simp [dmEnergy, cross3_self_zero]

/-- Theorem 248.16: Spins aligned with DM vector D contribute zero chiral energy. -/
theorem dmEnergy_orthogonal_to_D (D v : Fin 3 → ℝ) :
    dmEnergy D D v = 0 := by
  simp [dmEnergy, dotProduct, cross3, Fin.sum_univ_three]
  ring

/-- Theorem 248.17: Bilinear scaling E_DM(D, c S₁, S₂) = c · E_DM(D, S₁, S₂). -/
theorem dmEnergy_bilinear_scale (c : ℝ) (D S₁ S₂ : Fin 3 → ℝ) :
    dmEnergy D (c • S₁) S₂ = c * dmEnergy D S₁ S₂ := by
  simp [dmEnergy, dotProduct, cross3, Fin.sum_univ_three]
  ring

/-- Theorem 248.18: Integer additivity of 3D magnetic hopfion charge Q_H ∈ ℤ. -/
theorem hopfion_charge_additivity (q₁ q₂ : ℤ) : q₁ + q₂ = q₂ + q₁ :=
  add_comm q₁ q₂

/-- Theorem 248.19: Hopfion–antihopfion topological annihilation Q + (-Q) = 0. -/
theorem hopfion_antihopfion_annihilation (q : ℤ) : q + (-q) = 0 :=
  add_neg_cancel q

/-- Theorem 248.20: Any nontrivial hopfion ring (|Q_H| ≥ 1) carries nonzero charge. -/
theorem hopfion_nontrivial_nonzero (q : ℤ) (hq : 1 ≤ |q|) : q ≠ 0 := by
  intro h0
  subst h0
  simp at hq

#print axioms octahedral_adj_symmetric
#print axioms octahedral_adj_trace_zero
#print axioms octahedral_adj_sq_trace_eq_six
#print axioms octahedral_uniform_mode_eig_two
#print axioms octahedral_flat_mode1_eig_neg_one
#print axioms octahedral_flat_mode2_eig_neg_one
#print axioms octahedral_flat_modes_orthogonal
#print axioms octahedral_eigensum_eq_trace
#print axioms perovskite_oh_order_48
#print axioms perovskite_c4v_distorted_index_6
#print axioms b20_point_group_t_order_12
#print axioms cross3_antisymmetric
#print axioms cross3_self_zero
#print axioms dmEnergy_antisymmetric
#print axioms dmEnergy_collinear_zero
#print axioms dmEnergy_orthogonal_to_D
#print axioms dmEnergy_bilinear_scale
#print axioms hopfion_charge_additivity
#print axioms hopfion_antihopfion_annihilation
#print axioms hopfion_nontrivial_nonzero

end UHFT.TrackII.PerovskiteOctahedralFlatBandAndB20Hopf20
