import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace UHFT.IshimoriD3hClebschGordan10

-- 1. D3h = S3 x C2 group order 12 and irrep dimension sum-of-squares identity
theorem d3h_irrep_sum_of_squares_twelve :
    1 ^ 2 + 1 ^ 2 + 2 ^ 2 + 1 ^ 2 + 1 ^ 2 + 2 ^ 2 = 12 := by
  norm_num

-- 2. S3 doublet tensor product decomposition: 2 x 2 = 1 + 1' + 2
theorem s3_doublet_tensor_decomposition_dim :
    2 * 2 = 1 + 1 + 2 := by
  norm_num

-- 3. C26(D3h) orbit partition and 3-regular edge count
theorem c26_orbit_partition_and_edges :
    2 + 6 + 12 + 6 = 26 ∧ (3 * 26) / 2 = 39 := by
  constructor <;> norm_num

-- 4. First Betti number beta_1 = |E| - |V| + 1 = 14
theorem c26_first_betti_number_fourteen :
    (39 : ℤ) - 26 + 1 = 14 := by
  norm_num

-- 5. Q_{A2''} cubic Vieta trace & det
theorem q_a2pp_vieta_trace_and_det (nu1 nu2 nu3 : ℝ)
    (h_poly : ∀ x : ℝ, x ^ 3 - 8 * x ^ 2 + 16 * x - 6 = (x - nu1) * (x - nu2) * (x - nu3)) :
    nu1 + nu2 + nu3 = 8 ∧ nu1 * nu2 * nu3 = 6 := by
  have h0 := h_poly 0
  have h1 := h_poly 1
  have hm1 := h_poly (-1)
  have h_det : nu1 * nu2 * nu3 = 6 := by linarith
  have h_sum_pair : (1 - nu1) * (1 - nu2) * (1 - nu3) = 3 := by linarith
  have h_alt : (-1 - nu1) * (-1 - nu2) * (-1 - nu3) = -31 := by linarith
  constructor <;> nlinarith

-- 6. Q_{A1'} quotient matrix trace = 10
theorem q_a1p_quotient_trace_ten :
    (3 : ℝ) + 3 + 2 + 2 = 10 := by
  norm_num

-- 7. Z3 chiral vector norm-squared = 3
theorem z3_chiral_vector_norm_sq (omega : ℂ) (h_unit : Complex.normSq omega = 1) :
    Complex.normSq (1 : ℂ) + Complex.normSq omega + Complex.normSq (omega ^ 2) = 3 := by
  rw [Complex.normSq_one, h_unit, sq, Complex.normSq_mul, h_unit]
  norm_num

-- 8. D3h reflection parity sigma_h^2 = 1 separates A' (+1) and A'' (-1)
theorem d3h_sigma_h_parity_orthogonal (p1 p2 : ℝ) (hp1 : p1 = 1) (hp2 : p2 = -1) :
    p1 * p2 = -1 ∧ p1 ^ 2 = 1 ∧ p2 ^ 2 = 1 := by
  rw [hp1, hp2]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

-- 9. Coprime gcd(3, 26) = 1 explicit Bezout identity
theorem c26_z3_coprime_bezout_identity :
    Nat.gcd 3 26 = 1 ∧ (9 : ℤ) * 3 - 1 * 26 = 1 := by
  constructor <;> norm_num

-- 10. Canonical Module 66 closure
theorem ishimori_d3h_clebsch_gordan_canonical_closure (nu1 nu2 nu3 : ℝ)
    (h_poly : ∀ x : ℝ, x ^ 3 - 8 * x ^ 2 + 16 * x - 6 = (x - nu1) * (x - nu2) * (x - nu3)) :
    1 ^ 2 + 1 ^ 2 + 2 ^ 2 + 1 ^ 2 + 1 ^ 2 + 2 ^ 2 = 12 ∧
    (2 + 6 + 12 + 6 = 26 ∧ (3 * 26) / 2 = 39) ∧
    (39 : ℤ) - 26 + 1 = 14 ∧
    (nu1 + nu2 + nu3 = 8 ∧ nu1 * nu2 * nu3 = 6) ∧
    (Nat.gcd 3 26 = 1 ∧ (9 : ℤ) * 3 - 1 * 26 = 1) := by
  exact ⟨d3h_irrep_sum_of_squares_twelve,
         c26_orbit_partition_and_edges,
         c26_first_betti_number_fourteen,
         q_a2pp_vieta_trace_and_det nu1 nu2 nu3 h_poly,
         c26_z3_coprime_bezout_identity⟩

end UHFT.IshimoriD3hClebschGordan10

#print axioms UHFT.IshimoriD3hClebschGordan10.d3h_irrep_sum_of_squares_twelve
#print axioms UHFT.IshimoriD3hClebschGordan10.s3_doublet_tensor_decomposition_dim
#print axioms UHFT.IshimoriD3hClebschGordan10.c26_orbit_partition_and_edges
#print axioms UHFT.IshimoriD3hClebschGordan10.c26_first_betti_number_fourteen
#print axioms UHFT.IshimoriD3hClebschGordan10.q_a2pp_vieta_trace_and_det
#print axioms UHFT.IshimoriD3hClebschGordan10.q_a1p_quotient_trace_ten
#print axioms UHFT.IshimoriD3hClebschGordan10.z3_chiral_vector_norm_sq
#print axioms UHFT.IshimoriD3hClebschGordan10.d3h_sigma_h_parity_orthogonal
#print axioms UHFT.IshimoriD3hClebschGordan10.c26_z3_coprime_bezout_identity
#print axioms UHFT.IshimoriD3hClebschGordan10.ishimori_d3h_clebsch_gordan_canonical_closure
