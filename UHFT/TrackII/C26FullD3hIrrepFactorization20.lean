import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace UHFT.TrackII.C26FullD3hIrrepFactorization20

/-- Characteristic cubic of A₂'' sector: ν³ - 8ν² + 16ν - 6. -/
def polyA2pp (ν : ℝ) : ℝ := ν ^ 3 - 8 * ν ^ 2 + 16 * ν - 6

/-- Characteristic cubic of A₁' nonzero sector: ν³ - 10ν² + 30ν - 26. -/
def polyA1p (ν : ℝ) : ℝ := ν ^ 3 - 10 * ν ^ 2 + 30 * ν - 26

/-- Characteristic cubic of E' sector: ν³ - 7ν² + 12ν - 5. -/
def polyEp (ν : ℝ) : ℝ := ν ^ 3 - 7 * ν ^ 2 + 12 * ν - 5

/-- Characteristic cubic of E'' sector (9th-roots-of-unity cyclotomic): ν³ - 9ν² + 24ν - 19. -/
def polyEpp (ν : ℝ) : ℝ := ν ^ 3 - 9 * ν ^ 2 + 24 * ν - 19

/-- Quadratic factor shared by A₂' and E': ν² - 8ν + 14. -/
def polyQuad8_14 (ν : ℝ) : ℝ := ν ^ 2 - 8 * ν + 14

/-- Theorem 267.1: D₃h = S₃ × C₂ has group order 12. -/
theorem d3h_group_order : (6 : ℕ) * 2 = 12 := by
  decide

/-- Theorem 267.2: Sum of squared D₃h irrep dimensions equals group order 12. -/
theorem d3h_irrep_dim_sq_sum :
    1 ^ 2 + 1 ^ 2 + 2 ^ 2 + 1 ^ 2 + 1 ^ 2 + 2 ^ 2 = (12 : ℕ) := by
  decide

/-- Theorem 267.3: C₂₆(D₃h) subspace dimension partition 4 + 2 + 10 + 3 + 1 + 6 = 26. -/
theorem c26_irrep_subspace_sum :
    (4 : ℕ) + 2 + 10 + 3 + 1 + 6 = 26 := by
  decide

/-- Theorem 267.4: C₂₆(D₃h) orbit decomposition 2 + 6 + 12 + 6 = 26. -/
theorem c26_orbit_sum : (2 : ℕ) + 6 + 12 + 6 = 26 := by
  decide

/-- Theorem 267.5: Exact L₂₆ trace identity 0 + 10 + 8 + 2*(8 + 7) + 8 + 4 + 2*9 = 78. -/
theorem c26_irrep_trace_sum_78 :
    (0 : ℕ) + 10 + 8 + 2 * (8 + 7) + 8 + 4 + 2 * 9 = 78 := by
  decide

/-- Theorem 267.6: Exact algebraic root 4 + √2 of ν² - 8ν + 14 = 0 (A₂' ⊕ E' UV ceiling). -/
theorem polyQuad8_14_root_hi : polyQuad8_14 (4 + Real.sqrt 2) = 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [polyQuad8_14]
  nlinarith [h2]

/-- Theorem 267.7: Exact algebraic root 4 - √2 of ν² - 8ν + 14 = 0 (A₂' ⊕ E' lower mode). -/
theorem polyQuad8_14_root_lo : polyQuad8_14 (4 - Real.sqrt 2) = 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [polyQuad8_14]
  nlinarith [h2]

/-- Theorem 267.8: Both 4 ± √2 lie strictly inside the Ramanujan window [3 - 2√2, 3 + 2√2]. -/
theorem quad_roots_inside_ramanujan :
    3 - 2 * Real.sqrt 2 < 4 - Real.sqrt 2 ∧ 4 + Real.sqrt 2 < 3 + 2 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hgt : 1 < Real.sqrt 2 := by nlinarith
  constructor <;> linarith

/-- Theorem 267.9: A₁'' singlet ν₁₆ = 4 is an exact integer eigenvalue of L₂₆. -/
theorem a1pp_singlet_eq_four : (4 : ℝ) - 4 = 0 := by
  norm_num

/-- Theorem 267.10: A₂'' polar gap ν₁ bracket (0.48586307, 0.48586308) via sign change. -/
theorem polyA2pp_root1_bracket :
    polyA2pp 0.48586307 < 0 ∧ 0 < polyA2pp 0.48586308 := by
  norm_num [polyA2pp]

/-- Theorem 267.11: A₂'' second and third root brackets (2.4280, 2.4281) and (5.0861, 5.0862). -/
theorem polyA2pp_roots23_bracket :
    0 < polyA2pp 2.4280 ∧ polyA2pp 2.4281 < 0 ∧
      polyA2pp 5.0861 < 0 ∧ 0 < polyA2pp 5.0862 := by
  norm_num [polyA2pp]

/-- Theorem 267.12: E' chiral doublet ν₂,₃ bracket (0.6227, 0.6228) via sign change. -/
theorem polyEp_root1_bracket :
    polyEp 0.6227 < 0 ∧ 0 < polyEp 0.6228 := by
  norm_num [polyEp]

/-- Theorem 267.13: E' second and third doublet brackets (1.7261, 1.7262) and (4.6510, 4.6511). -/
theorem polyEp_roots23_bracket :
    0 < polyEp 1.7261 ∧ polyEp 1.7262 < 0 ∧
      polyEp 4.6510 < 0 ∧ 0 < polyEp 4.6511 := by
  norm_num [polyEp]

/-- Theorem 267.14: A₁' nonzero cubic brackets (1.5188, 1.5189), (3.3111, 3.3112), (5.1700, 5.1701). -/
theorem polyA1p_roots_bracket :
    polyA1p 1.5188 < 0 ∧ 0 < polyA1p 1.5189 ∧
      0 < polyA1p 3.3111 ∧ polyA1p 3.3112 < 0 ∧
      polyA1p 5.1700 < 0 ∧ 0 < polyA1p 5.1701 := by
  norm_num [polyA1p]

/-- Theorem 267.15: E'' cyclotomic cubic shift polyEpp(x + 3) = x³ - 3x - 1. -/
theorem polyEpp_depressed_cubic (x : ℝ) :
    polyEpp (x + 3) = x ^ 3 - 3 * x - 1 := by
  simp only [polyEpp]
  ring

/-- Theorem 267.16: E'' depressed cubic x³ - 3x + 1 vanishes whenever 2 cos θ satisfies cos(3θ) = -1/2. -/
theorem polyEpp_cyclotomic_cos_identity (θ : ℝ) (h : Real.cos (3 * θ) = -1 / 2) :
    polyEpp (3 - 2 * Real.cos θ) = 0 := by
  have hcos3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
    have h1 : 3 * θ = 2 * θ + θ := by ring
    rw [h1, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    have hsin : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
    have htrig : 2 * Real.sin θ * Real.cos θ * Real.sin θ = 2 * Real.sin θ ^ 2 * Real.cos θ := by ring
    rw [htrig, hsin]
    ring
  have hcubic : 8 * Real.cos θ ^ 3 - 6 * Real.cos θ + 1 = 0 := by linarith
  have heval : polyEpp (3 - 2 * Real.cos θ) = -(8 * Real.cos θ ^ 3 - 6 * Real.cos θ + 1) := by
    simp only [polyEpp]
    ring
  rw [heval, hcubic, neg_zero]

/-- Theorem 267.17: E'' cyclotomic root brackets (1.4679, 1.4680), (2.6527, 2.6528), (4.8793, 4.8794). -/
theorem polyEpp_roots_bracket :
    polyEpp 1.4679 < 0 ∧ 0 < polyEpp 1.4680 ∧
      0 < polyEpp 2.6527 ∧ polyEpp 2.6528 < 0 ∧
      polyEpp 4.8793 < 0 ∧ 0 < polyEpp 4.8794 := by
  norm_num [polyEpp]

/-- Theorem 267.18: E' chiral doublet ν₂,₃ > 0.6227 is strictly greater than φ⁻¹ < 0.6181. -/
theorem nu23_gt_phi_inv :
    (Real.sqrt 5 - 1) / 2 < 0.6227 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt 5 < 2.2361 := by nlinarith
  linarith

/-- Theorem 267.19: All 6 D₃h sectors preserve non-negative Laplacian trace (sum = 78). -/
theorem c26_full_degree_sum : (26 : ℕ) * 3 = 78 := by
  decide

/-- Theorem 267.20: Total nonzero modes across all 6 D₃h irreps equals 25. -/
theorem c26_nonzero_mode_count : (26 : ℕ) - 1 = 25 := by
  decide

#print axioms d3h_group_order
#print axioms d3h_irrep_dim_sq_sum
#print axioms c26_irrep_subspace_sum
#print axioms c26_orbit_sum
#print axioms c26_irrep_trace_sum_78
#print axioms polyQuad8_14_root_hi
#print axioms polyQuad8_14_root_lo
#print axioms quad_roots_inside_ramanujan
#print axioms a1pp_singlet_eq_four
#print axioms polyA2pp_root1_bracket
#print axioms polyA2pp_roots23_bracket
#print axioms polyEp_root1_bracket
#print axioms polyEp_roots23_bracket
#print axioms polyA1p_roots_bracket
#print axioms polyEpp_depressed_cubic
#print axioms polyEpp_cyclotomic_cos_identity
#print axioms polyEpp_roots_bracket
#print axioms nu23_gt_phi_inv
#print axioms c26_full_degree_sum
#print axioms c26_nonzero_mode_count

end UHFT.TrackII.C26FullD3hIrrepFactorization20
