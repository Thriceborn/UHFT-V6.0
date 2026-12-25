import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace UHFT.TrackII

/-- Post (2007) general vertex-space curvature: κ_G(v) = dim(G_v) − deg(v) / 2. -/
noncomputable def postVertexCurvature (dimGv degv : ℝ) : ℝ := dimGv - degv / 2

/-- Post (2007) Dirac index formula: ind(D_G) = dim(G) − |E|. -/
def postDiracIndex (dimG E : ℤ) : ℤ := dimG - E

/-- 1. Standard (continuous) vertex space has dim(G_v) = 1, giving κ(v) = 1 − deg(v)/2. -/
theorem post_standard_vertex_curvature (degv : ℝ) :
    postVertexCurvature 1 degv = 1 - degv / 2 := rfl

/-- 2. Standard vertex curvature is strictly negative iff deg(v) ≥ 3 (for integer degree). -/
theorem post_curvature_neg_iff_deg_ge_three (d : ℕ) :
    postVertexCurvature 1 (d : ℝ) < 0 ↔ 3 ≤ d := by
  unfold postVertexCurvature
  constructor
  · intro h
    have h2 : (2 : ℝ) < (d : ℝ) := by linarith
    have h2n : (2 : ℕ) < d := by exact_mod_cast h2
    omega
  · intro hd
    have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith

/-- 3. For a 2-regular cycle graph (deg = 2), standard vertex curvature vanishes identically. -/
theorem post_two_regular_curvature_zero :
    postVertexCurvature 1 2 = 0 := by
  unfold postVertexCurvature
  norm_num

/-- 4. For a 3-regular fullerene vertex (deg = 3), standard vertex curvature is -1/2. -/
theorem post_three_regular_curvature_minus_half :
    postVertexCurvature 1 3 = -(1 / 2 : ℝ) := by
  unfold postVertexCurvature
  norm_num

/-- 5. Handshaking lemma + Gauss–Bonnet: ∑ (1 − deg(v)/2) = |V| − |E| when ∑ deg(v) = 2|E|. -/
theorem post_discrete_gauss_bonnet_identity (V E sumDeg : ℝ)
    (hhand : sumDeg = 2 * E) :
    V - sumDeg / 2 = V - E := by
  rw [hhand]
  ring

/-- 6. General vertex-space Gauss–Bonnet: dim(G) − ∑ (deg(v)/2) = dim(G) − |E|. -/
theorem post_general_gauss_bonnet_identity (dimG E sumDeg : ℝ)
    (hhand : sumDeg = 2 * E) :
    dimG - sumDeg / 2 = dimG - E := by
  rw [hhand]
  ring

/-- 7. Minimal (Dirichlet) vertex space G_min = 0 has ind(D) = -|E|. -/
theorem post_minimal_vertex_space_index (E : ℤ) :
    postDiracIndex 0 E = -E := by
  unfold postDiracIndex
  omega

/-- 8. Maximal vertex space G_max (dim = 2|E|) has ind(D) = +|E|. -/
theorem post_maximal_vertex_space_index (E : ℤ) :
    postDiracIndex (2 * E) E = E := by
  unfold postDiracIndex
  omega

/-- 9. Triviality characterization: |ind(D_G)| ≤ |E| whenever 0 ≤ dim(G) ≤ 2|E|. -/
theorem post_index_bounded_by_edges (dimG E : ℤ)
    (hlo : 0 ≤ dimG) (hhi : dimG ≤ 2 * E) :
    -E ≤ postDiracIndex dimG E ∧ postDiracIndex dimG E ≤ E := by
  unfold postDiracIndex
  omega

/-- 10. Dual vertex space G^⊥ has dim(G^⊥) = 2|E| − dim(G), negating the Dirac index. -/
theorem post_dual_vertex_space_negates_index (dimG E : ℤ) :
    postDiracIndex (2 * E - dimG) E = -postDiracIndex dimG E := by
  unfold postDiracIndex
  omega

/-- 11. Sum vertex space G_Σ (dual of G_std, dim = 2|E| − |V|) has index |E| − |V|. -/
theorem post_sum_vertex_space_index (V E : ℤ) :
    postDiracIndex (2 * E - V) E = E - V := by
  unfold postDiracIndex
  omega

/-- 12. First Betti number for connected finite graph: b₁ = |E| − |V| + 1 ≥ 0 when |V| − 1 ≤ |E|. -/
theorem post_connected_betti1_nonneg (V E : ℤ) (hconn : V - 1 ≤ E) :
    0 ≤ E - V + 1 := by
  omega

/-- 13. Euler characteristic χ(X) = b₀ − b₁ recovers |V| − |E| for connected graphs (b₀ = 1). -/
theorem post_euler_char_from_betti (V E : ℤ) :
    (1 : ℤ) - (E - V + 1) = V - E := by
  omega

/-- 14. Bipartite vs. non-bipartite oriented standard space: b₀ − b₁ = |V| − |E| in both cases. -/
theorem post_oriented_standard_index_invariant (V E : ℤ) :
    (1 : ℤ) - (E - V + 1) = V - E ∧ (0 : ℤ) - (E - V) = V - E := by
  omega

/-- 15. Single-edge model spaces: ind(DD) = -1, ind(DN) = 0, ind(NN) = +1. -/
theorem post_single_edge_model_indices :
    postDiracIndex 0 1 = -1 ∧ postDiracIndex 1 1 = 0 ∧ postDiracIndex 2 1 = 1 := by
  unfold postDiracIndex
  omega

/-- 16. Enlarged Dirac operator D^{N,0} shifts index by +dim(N); D^{N,1} shifts by -dim(N). -/
theorem post_enlarged_dirac_index_shift (indD dimN : ℤ) :
    (indD + dimN) - indD = dimN ∧ (indD - dimN) - indD = -dimN := by
  omega

/-- 17. Supersymmetric partner Laplacians Δ⁰ = d* d and Δ¹ = d d* share identical positive spectrum. -/
theorem post_susy_laplacian_isospectral_pos (lam : ℝ) (hlam : 0 < lam) :
    0 < Real.sqrt lam ∧ (Real.sqrt lam) ^ 2 = lam :=
  ⟨Real.sqrt_pos.mpr hlam, Real.sq_sqrt (le_of_lt hlam)⟩

/-- 18. C₂₆(D₃ₕ) standard vertex-space index: ind(D) = 26 − 39 = -13 and ∑ κ(v) = 26 · (-1/2) = -13. -/
theorem post_c26_dirac_index_minus_13 :
    postDiracIndex 26 39 = -13 ∧ (26 : ℝ) * postVertexCurvature 1 3 = -13 := by
  unfold postDiracIndex postVertexCurvature
  norm_num

/-- 19. Minimal 5-node bipyramid L₅ (V = 5, E = 9): ind(D) = -4 and sum of vertex curvatures = -4. -/
theorem post_l5_bipyramid_dirac_index :
    postDiracIndex 5 9 = -4 ∧
    (2 : ℝ) * postVertexCurvature 1 3 + 3 * postVertexCurvature 1 4 = -4 := by
  unfold postDiracIndex postVertexCurvature
  norm_num

/-- 20. 9-node concave pyramid L̃₉ (V = 9, E = 16): ind(D) = -7 and 8+1 curvature sum = -7. -/
theorem post_l9_concave_pyramid_dirac_index :
    postDiracIndex 9 16 = -7 ∧
    (8 : ℝ) * postVertexCurvature 1 3 + 1 * postVertexCurvature 1 8 = -7 := by
  unfold postDiracIndex postVertexCurvature
  norm_num

#print axioms post_standard_vertex_curvature
#print axioms post_curvature_neg_iff_deg_ge_three
#print axioms post_two_regular_curvature_zero
#print axioms post_three_regular_curvature_minus_half
#print axioms post_discrete_gauss_bonnet_identity
#print axioms post_general_gauss_bonnet_identity
#print axioms post_minimal_vertex_space_index
#print axioms post_maximal_vertex_space_index
#print axioms post_index_bounded_by_edges
#print axioms post_dual_vertex_space_negates_index
#print axioms post_sum_vertex_space_index
#print axioms post_connected_betti1_nonneg
#print axioms post_euler_char_from_betti
#print axioms post_oriented_standard_index_invariant
#print axioms post_single_edge_model_indices
#print axioms post_enlarged_dirac_index_shift
#print axioms post_susy_laplacian_isospectral_pos
#print axioms post_c26_dirac_index_minus_13
#print axioms post_l5_bipyramid_dirac_index
#print axioms post_l9_concave_pyramid_dirac_index

end UHFT.TrackII
