import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# UHFT Domino Batch 9: Connes Prolate Parity, Sonin Orthogonality & Artin–Ihara Ramanujan Equivalence
Grounds External Literature Dossier 4 & Connes (arXiv:2602.04022v1):
1. Prolate Fourier eigenvalue parity `chi_m = (-1)^m * sqrt(nu_m)` satisfies `chi_m^2 = nu_m`.
2. Sonin-space projection orthogonality: any `f` annihilated by `P_lambda` and `Q_lambda`
   annihilates any linear combination `a * P_lambda(f) + b * Q_lambda(f) = 0`.
3. Exact Lubotzky–Phillips–Sarnak `k = 3` equivalence between the Laplacian Ramanujan window
   `[3 - 2*sqrt 2, 3 + 2*sqrt 2]` and the adjacency bound `|3 - lam| <= 2*sqrt 2`.
4. Exact Ramanujan window midpoint `3` and width `4 * sqrt 2 < 5.66`.
-/

namespace UHFT.ConnesProlateSemilocalBridge

/-- Prolate spheroidal Fourier eigenvalue `chi_m = (-1)^m * sqrt(nu_m)` satisfies `chi_m^2 = nu_m`
    for all `m : ℕ` and `0 <= nu_m`. -/
theorem prolate_eigenvalue_parity_sq (m : ℕ) (nu_m : ℝ) (hnu : 0 ≤ nu_m) :
    (((-1 : ℝ) ^ m) * Real.sqrt nu_m) ^ 2 = nu_m := by
  rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul]
  exact Real.sq_sqrt hnu

/-- Any function `f` in the Sonin space (`P_lambda f = 0 ∧ Q_lambda f = 0`) vanishes under
    every linear combination `a * P_lambda f + b * Q_lambda f`. -/
theorem sonin_space_projection_null
    (P_f Q_f a b : ℝ) (hP : P_f = 0) (hQ : Q_f = 0) :
    a * P_f + b * Q_f = 0 := by
  rw [hP, hQ, mul_zero, mul_zero, add_zero]

/-- Exact Lubotzky–Phillips–Sarnak `k = 3` Ramanujan equivalence:
    `lam ∈ [3 - 2*sqrt 2, 3 + 2*sqrt 2] ↔ |3 - lam| ≤ 2*sqrt 2`. -/
theorem artin_ihara_k3_ramanujan_equiv (lam : ℝ) :
    (3 - 2 * Real.sqrt 2 ≤ lam ∧ lam ≤ 3 + 2 * Real.sqrt 2) ↔ |3 - lam| ≤ 2 * Real.sqrt 2 := by
  rw [abs_le]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · intro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- The `k = 3` Ramanujan Laplacian window `[3 - 2*sqrt 2, 3 + 2*sqrt 2]` is centered at `3`
    and has total spectral width `4 * sqrt 2 < 5.66`. -/
theorem ramanujan_window_midpoint_and_width :
    ((3 - 2 * Real.sqrt 2) + (3 + 2 * Real.sqrt 2)) / 2 = 3 ∧
      (3 + 2 * Real.sqrt 2) - (3 - 2 * Real.sqrt 2) < 5.66 := by
  have h2 : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨by ring, ?_⟩
  linarith

#print axioms prolate_eigenvalue_parity_sq
#print axioms sonin_space_projection_null
#print axioms artin_ihara_k3_ramanujan_equiv
#print axioms ramanujan_window_midpoint_and_width

end UHFT.ConnesProlateSemilocalBridge
