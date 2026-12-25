import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# UHFT Track 3: Connes–Sonin Archimedean Kernel Positivity & Hadamard Regularization
Grounds Connes (2026) arXiv:2602.04022v1 and the patched Bombieri–Weil solver:
1. Positive-semidefiniteness of the rank-1 Archimedean pole kernel `4 * du * (∑ v_i cosh(u_i/2))^2 >= 0`.
2. Codimension-2 Mellin orthogonality `∑ v_i cosh(u_i/2) = 0` annihilates the rank-1 pole term
   identically (Connes' `g_hat(± i/2) = 0` subspace).
3. Strict positivity of the Archimedean local constant `c_diag = ln(8*pi) + gamma_E + pi/2 > 0`.
4. Hadamard row-sum diagonal shift `- ∑ W_gamma >= 0` when off-diagonal digamma entries
   `W_gamma <= 0`.
-/

namespace UHFT.ConnesSoninArchimedean

/-- Explicit hyperbolic cosine `(exp(x) + exp(-x)) / 2`. -/
noncomputable def coshHalf (u : ℝ) : ℝ :=
  (Real.exp (u / 2) + Real.exp (-(u / 2))) / 2

/-- The rank-1 Archimedean pole quadratic form `4 * du * (∑ i, v i * coshHalf (u i))^2`
    is non-negative for any grid spacing `du >= 0`. -/
theorem archimedean_pole_kernel_psd
    {N : ℕ} (du : ℝ) (hdu : 0 ≤ du) (u v : Fin N → ℝ) :
    0 ≤ 4 * du * (∑ i : Fin N, v i * coshHalf (u i)) ^ 2 := by
  exact mul_nonneg (by linarith) (sq_nonneg _)

/-- Under Connes' Mellin orthogonality constraint `∑ i, v i * coshHalf (u i) = 0`
    (`g_hat(± i/2) = 0`), the rank-1 pole kernel vanishes identically on the Sonin/Weil subspace. -/
theorem mellin_pole_orthogonality_kills_rank1
    {N : ℕ} (du : ℝ) (u v : Fin N → ℝ)
    (h_mellin : (∑ i : Fin N, v i * coshHalf (u i)) = 0) :
    4 * du * (∑ i : Fin N, v i * coshHalf (u i)) ^ 2 = 0 := by
  rw [h_mellin]
  ring

/-- Strict positivity of the patched Archimedean local diagonal constant
    `c_diag = ln(8 * pi) + gamma_E + pi / 2 > 0` (for `gamma_E > 0.577`). -/
theorem archimedean_local_constant_pos
    (gamma_E : ℝ) (hgamma : 0.577 < gamma_E) :
    0 < Real.log (8 * Real.pi) + gamma_E + Real.pi / 2 := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have h8pi : 1 < 8 * Real.pi := by linarith
  have hlog : 0 < Real.log (8 * Real.pi) := Real.log_pos h8pi
  linarith

/-- Hadamard digamma row-sum regularization: when off-diagonal digamma entries satisfy
    `W_gamma i <= 0`, subtracting `∑ W_gamma i` adds a non-negative shift to `c_diag`,
    preserving strict diagonal positivity. -/
theorem hadamard_row_sum_preserves_diagonal_pos
    {N : ℕ} (c_diag : ℝ) (W_row : Fin N → ℝ)
    (hc : 0 < c_diag) (hW : ∀ j : Fin N, W_row j ≤ 0) :
    0 < c_diag - ∑ j : Fin N, W_row j := by
  have hsum : (∑ j : Fin N, W_row j) ≤ 0 :=
    Finset.sum_nonpos (fun j _ => hW j)
  linarith

#print axioms archimedean_pole_kernel_psd
#print axioms mellin_pole_orthogonality_kills_rank1
#print axioms archimedean_local_constant_pos
#print axioms hadamard_row_sum_preserves_diagonal_pos

end UHFT.ConnesSoninArchimedean
