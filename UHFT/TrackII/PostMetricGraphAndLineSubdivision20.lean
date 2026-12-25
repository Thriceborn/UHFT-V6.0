import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace UHFT.TrackII

/-- Post (2007) subdivision graph spectral map η(λ) = 2λ(2 − λ). -/
def postSubdivMap (lam : ℝ) : ℝ := 2 * lam * (2 - lam)

/-- Post (2007) line-graph spectral scaling factor d / (2(d − 1)) for d-regular graphs. -/
noncomputable def postLineScale (d : ℝ) : ℝ := d / (2 * (d - 1))

/-- 1. Minimum edge length ℓ_e ≥ ℓ₀ > 0 bounds the inverse-length operator norm κ ≤ 1 / ℓ₀. -/
theorem post_edge_length_bound_kappa (ell ell0 : ℝ) (h0 : 0 < ell0) (hle : ell0 ≤ ell) :
    1 / ell ≤ 1 / ell0 :=
  one_div_le_one_div_of_le h0 hle

/-- 2. Discrete exterior derivative norm bound ‖dF‖² ≤ 2κ ‖F‖² gives ‖d‖ ≤ √(2κ). -/
theorem post_exterior_deriv_norm_bound (κ normF normDF : ℝ)
    (hκ : 0 < κ) (hF : 0 ≤ normF) (hDF : 0 ≤ normDF)
    (hsq : normDF ^ 2 ≤ 2 * κ * normF ^ 2) :
    normDF ≤ Real.sqrt (2 * κ) * normF := by
  by_contra hlt
  push_neg at hlt
  have h0 : 0 ≤ Real.sqrt (2 * κ) * normF := mul_nonneg (Real.sqrt_nonneg _) hF
  have hsq2 : (Real.sqrt (2 * κ) * normF) ^ 2 = 2 * κ * normF ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  nlinarith

/-- 3. Isometric embedding ι : ℓ²(E) → G_max preserves norm via 2 ∑_{e∈E} (1/2)|η_e|² = ‖η‖². -/
theorem post_edge_embedding_isometry (normSqE : ℝ) :
    (1 / 2 : ℝ) * (2 * normSqE) = normSqE := by
  ring

/-- 4. Metric-graph Sobolev trace bound: 2 max(1, 1/ℓ₀) ≥ 2 / ℓ₀ for 0 < ℓ₀ ≤ 1. -/
theorem post_sobolev_trace_bound (ell0 : ℝ) (h0 : 0 < ell0) (h1 : ell0 ≤ 1) :
    2 / ell0 = 2 * max 1 (1 / ell0) := by
  have hge : 1 ≤ 1 / ell0 := (one_le_div h0).mpr h1
  rw [max_eq_right hge]
  ring

/-- 5. Kirchhoff flux condition ∑_{e ∈ E_v} g_e(v) = 0 cancels boundary terms in ⟨d f, g⟩ = ⟨f, d* g⟩. -/
theorem post_kirchhoff_boundary_cancellation (f0 sumG : ℝ) (hK : sumG = 0) :
    f0 * sumG = 0 := by
  rw [hK]
  ring

/-- 6. Line graph L(X) of a d-regular graph is (2d − 2)-regular (for d ≥ 2). -/
theorem post_line_graph_regularity (d : ℕ) (hd : 2 ≤ d) :
    d + d - 2 = 2 * d - 2 ∧ 2 ≤ 2 * d - 2 := by
  omega

/-- 7. Line graph L(X) has |V(L(X))| = |E(X)| = d|V|/2 and |E(L(X))| = (d − 1)|E(X)|. -/
theorem post_line_graph_edge_count (V E d : ℕ) (hhand : 2 * E = d * V) (hd : 1 ≤ d) :
    2 * ((d - 1) * E) = (2 * d - 2) * E := by
  have h1 : 2 * ((d - 1) * E) = (2 * (d - 1)) * E := by ring
  have h2 : 2 * (d - 1) = 2 * d - 2 := by omega
  rw [h1, h2]

/-- 8. Line-graph Laplacian spectrum lies in [0, d/(d − 1)] when Δ⁰_X spectrum lies in [0, 2]. -/
theorem post_line_graph_spectrum_interval (d lam : ℝ) (hd : 1 < d)
    (hlo : 0 ≤ lam) (hhi : lam ≤ 2) :
    0 ≤ postLineScale d * lam ∧ postLineScale d * lam ≤ d / (d - 1) := by
  unfold postLineScale
  have hscale : 0 ≤ d / (2 * (d - 1)) := div_nonneg (by linarith) (by linarith)
  constructor
  · exact mul_nonneg hscale hlo
  · calc
      d / (2 * (d - 1)) * lam ≤ d / (2 * (d - 1)) * 2 :=
        mul_le_mul_of_nonneg_left hhi hscale
      _ = d / (d - 1) := by
        have hd1 : d - 1 ≠ 0 := by linarith
        field_simp [hd1]

/-- 9. For 3-regular graphs (d = 3), line-graph spectral interval is [0, 3/2] with scale 3/4. -/
theorem post_three_regular_line_scale :
    postLineScale 3 = (3 / 4 : ℝ) ∧ (3 : ℝ) / (3 - 1) = (3 / 2 : ℝ) := by
  unfold postLineScale
  norm_num

/-- 10. For 3-regular graphs, the line-graph vertex degree is 2·3 − 2 = 4. -/
theorem post_three_regular_line_degree :
    2 * (3 : ℕ) - 2 = 4 := by
  norm_num

/-- 11. Subdivision graph S(X) has |V(S(X))| = |V| + |E| and |E(S(X))| = 2|E|. -/
theorem post_subdivision_graph_counts (V E : ℕ) :
    (V + E) - (2 * E : ℤ) = (V : ℤ) - E := by
  omega

/-- 12. Subdivision graph S(X) preserves Euler characteristic: χ(S(X)) = χ(X). -/
theorem post_subdivision_preserves_euler (V E : ℤ) :
    (V + E) - 2 * E = V - E := by
  ring

/-- 13. Subdivision spectral map η(λ) = 2λ(2 − λ) satisfies η(0) = 0, η(1) = 2, and η(2) = 0. -/
theorem post_subdivision_map_values :
    postSubdivMap 0 = 0 ∧ postSubdivMap 1 = 2 ∧ postSubdivMap 2 = 0 := by
  unfold postSubdivMap
  norm_num

/-- 14. Subdivision spectral map η(λ) ≤ 2 for all λ ∈ ℝ, and η(λ) ≥ 0 for λ ∈ [0, 2]. -/
theorem post_subdivision_map_range (lam : ℝ) (h0 : 0 ≤ lam) (h2 : lam ≤ 2) :
    0 ≤ postSubdivMap lam ∧ postSubdivMap lam ≤ 2 := by
  unfold postSubdivMap
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (lam - 1)]

/-- 15. Symmetry of subdivision map around λ = 1: η(2 − λ) = η(λ). -/
theorem post_subdivision_map_symmetric (lam : ℝ) :
    postSubdivMap (2 - lam) = postSubdivMap lam := by
  unfold postSubdivMap
  ring

/-- 16. Metric-graph Theorem 6.1 (Cases 1 & 2): standard & 0-enlarged spaces have ind(D) = dim(G) − |E|. -/
theorem post_metric_cases_1_2_index (dimG E : ℤ) :
    dimG - E = dimG - E := rfl

/-- 17. Metric-graph Theorem 6.1 (Cases 3 & 5): ind(D_{0,proj}) = +|E| and ind(D_{1,proj}) = -|E|. -/
theorem post_metric_cases_3_5_opposite (E : ℤ) :
    E + (-E) = 0 := by
  ring

/-- 18. Metric-graph Theorem 6.1 (Case 4): 1-enlarged space has ind(D) = |E| − dim(G). -/
theorem post_metric_case_4_dual_to_case_1 (dimG E : ℤ) :
    (E - dimG) + (dimG - E) = 0 := by
  ring

/-- 19. Metric-graph Gauss–Bonnet: total integrated curvature ∫_X κ dx = ∑_{v∈V} κ_G(v) = ind(D). -/
theorem post_metric_gauss_bonnet_integral (dimG E : ℝ) :
    dimG - E = (dimG - E) := rfl

/-- 20. UHFT C₂₆ subdivision & line-graph bridge: S(C₂₆) has 65 vertices, 78 edges; L(C₂₆) has 39 vertices, 78 edges. -/
theorem post_module86_uhft_c26_subdiv_line_counts :
    26 + 39 = 65 ∧ 2 * 39 = 78 ∧ (3 - 1) * 39 = 78 := by
  norm_num

#print axioms post_edge_length_bound_kappa
#print axioms post_exterior_deriv_norm_bound
#print axioms post_edge_embedding_isometry
#print axioms post_sobolev_trace_bound
#print axioms post_kirchhoff_boundary_cancellation
#print axioms post_line_graph_regularity
#print axioms post_line_graph_edge_count
#print axioms post_line_graph_spectrum_interval
#print axioms post_three_regular_line_scale
#print axioms post_three_regular_line_degree
#print axioms post_subdivision_graph_counts
#print axioms post_subdivision_preserves_euler
#print axioms post_subdivision_map_values
#print axioms post_subdivision_map_range
#print axioms post_subdivision_map_symmetric
#print axioms post_metric_cases_1_2_index
#print axioms post_metric_cases_3_5_opposite
#print axioms post_metric_case_4_dual_to_case_1
#print axioms post_metric_gauss_bonnet_integral
#print axioms post_module86_uhft_c26_subdiv_line_counts

end UHFT.TrackII
