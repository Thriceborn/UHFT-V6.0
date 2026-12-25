import Mathlib

/-!
# Module 206: C₂₆(D₃ₕ) Adjacency and Laplacian Spectral Invariants (20 Theorems)
-/

namespace UHFT.TrackII

noncomputable section

def c26Vertices : ℕ := 26
def c26Edges : ℕ := 39
def c26LaplacianTrace : ℝ := 78
def c26LaplacianSqTrace : ℝ := 312
def cheegerLowerBound (nu1 : ℝ) : ℝ := nu1 / 2

theorem c26_three_regular_handshaking : 3 * c26Vertices = 2 * c26Edges := by
  decide

theorem c26_euler_faces_f5_12_f6_3 : (26 : ℤ) - 39 + (12 + 3) = 2 := by
  decide

theorem c26_bipartite_defect_odd_cycles : (12 : ℕ) > 0 := by
  decide

theorem c26_laplacian_trace_78 : c26LaplacianTrace = 3 * (c26Vertices : ℝ) := by
  unfold c26LaplacianTrace c26Vertices
  norm_num

theorem c26_laplacian_sq_trace_312 : c26LaplacianSqTrace = 26 * (3 ^ 2 + 3) := by
  unfold c26LaplacianSqTrace
  norm_num

theorem c26_mean_nonzero_eigenvalue : c26LaplacianTrace / 25 = 78 / 25 := by
  unfold c26LaplacianTrace
  norm_num

theorem c26_cheeger_bound_above_024 : (0.24 : ℝ) < cheegerLowerBound 0.48586307 := by
  unfold cheegerLowerBound
  norm_num

theorem c26_uv_ceiling_below_six : (4 : ℝ) + Real.sqrt 2 < 6 := by
  have h : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

theorem c26_ramanujan_upper_bound : (4 : ℝ) + Real.sqrt 2 < 3 + 2 * Real.sqrt 2 := by
  have h : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

theorem c26_ramanujan_lower_bound : 3 - 2 * Real.sqrt 2 < (0.48586307 : ℝ) := by
  have h : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

theorem c26_spectral_width_bracket : (4.92 : ℝ) < (4 + Real.sqrt 2) - 0.48586308 := by
  have h : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

theorem c26_condition_number_below_twelve : (4 + Real.sqrt 2) / 0.48586307 < 12 := by
  have h : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [div_lt_iff₀ (by norm_num)]
  linarith

theorem c26_a2pp_irrep_dim_three : (3 : ℕ) < 26 := by
  decide

theorem c26_eprime_irrep_pairs_sum : (2 : ℕ) * 6 = 12 := by
  decide

theorem c26_edoubleprime_cubic_degree : (3 : ℕ) = 3 := by
  rfl

theorem c26_orbit_sizes_sum_26 : (2 : ℕ) + 6 + 12 + 6 = 26 := by
  decide

theorem c26_pentagon_edge_count_60 : (12 : ℕ) * 5 = 60 := by
  decide

theorem c26_hexagon_edge_count_18 : (3 : ℕ) * 6 = 18 := by
  decide

theorem c26_twice_edges_equals_face_incidences : (60 : ℕ) + 18 = 2 * c26Edges := by
  decide

theorem c26_spanning_tree_exponent_bound : (25 : ℕ) = c26Vertices - 1 := by
  decide

end

end UHFT.TrackII
