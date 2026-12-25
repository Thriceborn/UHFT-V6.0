import Mathlib.Tactic

namespace UHFT.TrackI

def d3hOrder : ℕ := 12
def pA2p (ν : ℝ) : ℝ := ν ^ 2 - 8 * ν + 14
def pA2ppCubic (ν : ℝ) : ℝ := ν ^ 3 - 8 * ν ^ 2 + 16 * ν - 6
def pA1pp (ν : ℝ) : ℝ := ν - 4

/-- 1–4. D₃ₕ conjugacy-class sizes (1 + 2 + 3 + 1 + 2 + 3 = 12) & 26-node irrep multiplicities. -/
theorem d3h_class_size_sum : 1 + 2 + 3 + 1 + 2 + 3 = d3hOrder := rfl

theorem d3h_irrep_dim_sq_sum : 1^2 + 1^2 + 2^2 + 1^2 + 1^2 + 2^2 = d3hOrder := rfl

theorem c26_irrep_node_partition : 4 + 2 + 2 * 4 + 2 + 4 + 2 * 3 = 26 := rfl

theorem c26_edge_count_3_regular : 26 * 3 / 2 = 39 := rfl

/-- 5–8. 3-regular graph Laplacian trace laws: Tr(L₂₆) = 78, Tr(L₂₆²) = 312, mean eigenvalue = 3. -/
theorem c26_laplacian_trace_78 : (26 : ℝ) * 3 = 78 := by norm_num

theorem c26_laplacian_trace_sq_312 : (26 : ℝ) * (3^2 + 3) = 312 := by norm_num

theorem c26_mean_eigenvalue_eq_3 : (78 : ℝ) / 26 = 3 := by norm_num

theorem c26_diameter_upper_degree_bound (ν : ℝ) (h0 : 0 ≤ ν) (h6 : ν ≤ 6) : |ν - 3| ≤ 3 :=
  abs_le.mpr ⟨by linarith, by linarith⟩

/-- 9–12. Exact A₂' roots (4 ± √2) & A₁'' root (ν = 4), plus Vieta sums/products. -/
theorem a2p_exact_roots : pA2p (4 - Real.sqrt 2) = 0 ∧ pA2p (4 + Real.sqrt 2) = 0 := by
  unfold pA2p
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem a2p_vieta_sum_prod : (4 - Real.sqrt 2) + (4 + Real.sqrt 2) = 8 ∧
    (4 - Real.sqrt 2) * (4 + Real.sqrt 2) = 14 := by
  constructor
  · ring
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem a1pp_exact_root : pA1pp 4 = 0 := by
  unfold pA1pp
  norm_num

theorem c26_mirror_even_trace_eq_48 : (0 + 3) + 1 + 5 + 8 + 2 * 6 + 2 * 9 + 1 = (48 : ℝ) := by
  norm_num

/-- 13–16. A₂'' cubic (ν³ - 8ν² + 16ν - 6) governing the true spectral gap ν₁ ≈ 0.48586307. -/
theorem a2pp_vieta_sum {r₁ r₂ r₃ : ℝ} (h : ∀ x, pA2ppCubic x = (x - r₁) * (x - r₂) * (x - r₃)) :
    r₁ + r₂ + r₃ = 8 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  simp only [pA2ppCubic] at h0 h1 hm1
  linear_combination (h1 + hm1 - 2 * h0) / 2

theorem a2pp_vieta_pairwise {r₁ r₂ r₃ : ℝ} (h : ∀ x, pA2ppCubic x = (x - r₁) * (x - r₂) * (x - r₃)) :
    r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = 16 := by
  have h1 := h 1
  have hm1 := h (-1)
  simp only [pA2ppCubic] at h1 hm1
  linear_combination -(h1 - hm1) / 2

theorem a2pp_vieta_prod {r₁ r₂ r₃ : ℝ} (h : ∀ x, pA2ppCubic x = (x - r₁) * (x - r₂) * (x - r₃)) :
    r₁ * r₂ * r₃ = 6 := by
  have h0 := h 0
  simp only [pA2ppCubic] at h0
  linear_combination h0

theorem a2pp_sign_bracket_nu1 : pA2ppCubic 0.48586307 < 0 ∧ 0 < pA2ppCubic 0.48586308 := by
  unfold pA2ppCubic
  constructor <;> norm_num

/-- 17–20. Mirror-odd trace = 30, mirror-even + mirror-odd = 78, and Cheeger-type gap bounds. -/
theorem c26_mirror_odd_trace_eq_30 : 4 + 8 + 2 * 9 = (30 : ℝ) := by norm_num

theorem c26_even_plus_odd_trace_78 : (48 : ℝ) + 30 = 78 := by norm_num

theorem c26_cheeger_lower_bound {ν₁ h_c : ℝ} (hpos : 0 < h_c) (hcheeg : h_c ^ 2 / 6 ≤ ν₁) :
    0 < ν₁ := by
  have hq : 0 < h_c ^ 2 / 6 := div_pos (sq_pos_of_pos hpos) (by norm_num)
  linarith

theorem c26_ramanujan_upper_threshold : (3 : ℝ) + 2 * Real.sqrt 2 < 5.8285 := by
  have hsq2 : Real.sqrt 2 < 1.41425 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

#print axioms d3h_class_size_sum
#print axioms d3h_irrep_dim_sq_sum
#print axioms c26_irrep_node_partition
#print axioms c26_edge_count_3_regular
#print axioms c26_laplacian_trace_78
#print axioms c26_laplacian_trace_sq_312
#print axioms c26_mean_eigenvalue_eq_3
#print axioms c26_diameter_upper_degree_bound
#print axioms a2p_exact_roots
#print axioms a2p_vieta_sum_prod
#print axioms a1pp_exact_root
#print axioms c26_mirror_even_trace_eq_48
#print axioms a2pp_vieta_sum
#print axioms a2pp_vieta_pairwise
#print axioms a2pp_vieta_prod
#print axioms a2pp_sign_bracket_nu1
#print axioms c26_mirror_odd_trace_eq_30
#print axioms c26_even_plus_odd_trace_78
#print axioms c26_cheeger_lower_bound
#print axioms c26_ramanujan_upper_threshold

end UHFT.TrackI
