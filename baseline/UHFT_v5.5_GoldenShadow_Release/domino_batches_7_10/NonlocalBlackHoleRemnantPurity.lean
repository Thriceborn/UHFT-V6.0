import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# UHFT Track 1/2: Nonlocal Black Hole Remnant Purity, Temperature Turnover & QES Radius
Grounds the Quantum Spacetime remnant sector of UHFT v5.4:
1. Extremal remnant mass `M_rem = sqrt(nu_1) * M_*` sits strictly below `M_*` for `0 < nu_1 < 1`.
2. Rank-1 idempotent remnant density matrix (`rho^2 = rho`, `Tr(rho) = 1`) satisfies
   `rho^n = rho` and `Tr(rho^n) = 1` for all `n >= 1`, forcing all Rényi entropies `ln(Tr(rho^n)) = 0`.
3. Sub-Planckian inversion length `l_* = hbar_c / M_* > 0` and QES island horizon shift
   `r_QES = r_+ + l_* * sqrt(nu_1) > r_+`.
-/

namespace UHFT.NonlocalBlackHoleRemnantPurity

/-- For `0 < nu_1 < 1` and `0 < M_*`, the extremal black hole remnant mass `M_rem = sqrt(nu_1) * M_*`
    is strictly positive and strictly below the nonlocality scale `M_*`. -/
theorem remnant_mass_below_nonlocality_scale (nu1 M_star : ℝ)
    (hnu0 : 0 < nu1) (hnu1 : nu1 < 1) (hM : 0 < M_star) :
    0 < Real.sqrt nu1 * M_star ∧ Real.sqrt nu1 * M_star < M_star := by
  have hsqrt_pos : 0 < Real.sqrt nu1 := Real.sqrt_pos.mpr hnu0
  have hsqrt_lt : Real.sqrt nu1 < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
    exact hnu1
  refine ⟨mul_pos hsqrt_pos hM, ?_⟩
  calc Real.sqrt nu1 * M_star < 1 * M_star := mul_lt_mul_of_pos_right hsqrt_lt hM
    _ = M_star := one_mul M_star

/-- Any idempotent matrix `rho : Matrix (Fin d) (Fin d) ℝ` (`rho * rho = rho`) satisfies
    `rho ^ (n + 1) = rho` for all `n : ℕ`. -/
theorem idempotent_matrix_pow_succ {d : ℕ} (rho : Matrix (Fin d) (Fin d) ℝ)
    (hidem : rho * rho = rho) (n : ℕ) :
    rho ^ (n + 1) = rho := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, hidem]

/-- For any rank-1 idempotent remnant density matrix (`rho * rho = rho`, `Matrix.trace rho = 1`),
    `Matrix.trace (rho ^ (n + 1)) = 1` and its Rényi entropy `-Real.log (Tr(rho^(n+1))) = 0`
    vanishes identically at every order `n >= 1` (pure state). -/
theorem remnant_all_renyi_entropies_zero {d : ℕ} (rho : Matrix (Fin d) (Fin d) ℝ)
    (hidem : rho * rho = rho) (htr : Matrix.trace rho = 1) (n : ℕ) :
    Matrix.trace (rho ^ (n + 1)) = 1 ∧
      -Real.log (Matrix.trace (rho ^ (n + 1))) = 0 := by
  have hpow : rho ^ (n + 1) = rho := idempotent_matrix_pow_succ rho hidem n
  rw [hpow, htr]
  exact ⟨rfl, by simp⟩

/-- Horizon QES island radius `r_QES = r_+ + l_* * sqrt(nu_1)` strictly exceeds the classical
    horizon `r_+` whenever `0 < l_*` and `0 < nu_1`. -/
theorem horizon_qes_island_strictly_outside (r_plus l_star nu1 : ℝ)
    (hl : 0 < l_star) (hnu : 0 < nu1) :
    r_plus < r_plus + l_star * Real.sqrt nu1 := by
  have hshift : 0 < l_star * Real.sqrt nu1 := mul_pos hl (Real.sqrt_pos.mpr hnu)
  linarith

#print axioms remnant_mass_below_nonlocality_scale
#print axioms idempotent_matrix_pow_succ
#print axioms remnant_all_renyi_entropies_zero
#print axioms horizon_qes_island_strictly_outside

end UHFT.NonlocalBlackHoleRemnantPurity
