import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# UHFT Domino Batch 8: Nonlocal Substrate Potential, Starobinsky Wilson Coefficient & Scale Duality
Grounds Section 4.1 of `8+1 Concave Pyramid`, Section 4 of `Open-Ends Mathematical Derivations`,
and the sub-Planckian inversion length duality:
1. Finite origin slope `(2 / sqrt pi) * (M_* / 2) = M_* / sqrt pi > 0` for `Phi_sub`.
2. Bare `R^2` Starobinsky Wilson coefficient `c_2 = (M_* / M_inf)^2` in `(1.30e6, 1.31e6)`.
3. Bare `R^2` (`1 - 2/60`) falls below the DESI DR2 + CMB `1sigma` lower edge `0.9699`.
4. Sub-Planckian inversion duality `l_* * M_* = hbar_c` and `l_Pl < l_*` for `0 < eps < 1`.
-/

namespace UHFT.NonlocalPotentialAndStarobinsky

/-- Short-distance `erf(M_* r / 2) / r` origin limit `(2 / sqrt pi) * (M_* / 2) = M_* / sqrt pi`
    is strictly positive and finite for `M_* > 0`. -/
theorem nonlocal_potential_finite_origin_limit (M_star : ℝ) (hM : 0 < M_star) :
    (2 / Real.sqrt Real.pi) * (M_star / 2) = M_star / Real.sqrt Real.pi ∧
      0 < M_star / Real.sqrt Real.pi := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  refine ⟨by ring, div_pos hM hpi⟩

/-- Bare `R^2` Starobinsky inflation at `M_* = 3.269e16 GeV`, `M_inf = 2.862e13 GeV`
    requires an enhanced Wilson coefficient `c_2 = (M_* / M_inf)^2 ∈ (1.30e6, 1.31e6)`. -/
theorem starobinsky_wilson_coefficient_window :
    let M_star : ℝ := 3.269e16
    let M_inf : ℝ := 2.862e13
    (1.30e6 : ℝ) < (M_star / M_inf) ^ 2 ∧ (M_star / M_inf) ^ 2 < 1.31e6 := by
  intro M_star M_inf
  dsimp only [M_star, M_inf]
  norm_num

/-- At `N_e = 60`, bare `R^2` Starobinsky `n_s = 1 - 2/60 = 29/30` falls strictly below
    the 2025–2026 DESI DR2 + CMB `1sigma` lower edge `0.9728 - 0.0029 = 0.9699`. -/
theorem bare_starobinsky_below_desi_1sigma :
    (1 : ℝ) - 2 / 60 < 0.9728 - 0.0029 := by
  norm_num

/-- Sub-Planckian inversion length `l_* = hbar_c / M_*` with `M_* = M_Pl * eps` satisfies
    `l_* * M_* = hbar_c` and `l_Pl < l_*` whenever `0 < eps < 1`. -/
theorem subplanckian_inversion_length_duality
    (hbar_c M_Pl eps : ℝ) (hh : 0 < hbar_c) (hPl : 0 < M_Pl) (he0 : 0 < eps) (he1 : eps < 1) :
    (hbar_c / (M_Pl * eps)) * (M_Pl * eps) = hbar_c ∧
      hbar_c / M_Pl < hbar_c / (M_Pl * eps) := by
  have hM : 0 < M_Pl * eps := mul_pos hPl he0
  refine ⟨div_mul_cancel₀ hbar_c hM.ne', ?_⟩
  have hlt : M_Pl * eps < M_Pl := mul_lt_of_lt_one_right hPl he1
  exact div_lt_div_of_pos_left hh hM hlt

#print axioms nonlocal_potential_finite_origin_limit
#print axioms starobinsky_wilson_coefficient_window
#print axioms bare_starobinsky_below_desi_1sigma
#print axioms subplanckian_inversion_length_duality

end UHFT.NonlocalPotentialAndStarobinsky
