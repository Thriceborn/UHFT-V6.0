import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# UHFT Track 2 / Geometry: 8+1 Concave Pyramid (C_{4v}) Wave-Sorting & Z_3 Triad Cancellation
Grounds "UHFT Branch Implication — 8+1 Concave Pyramid & H4-C4v Wave-Sorting Architectures":
1. Exact apex decoupling for all 7 transverse `C_{4v}` modes (`∑_{i < 8} v_i = 0`).
2. Exact axial breathing eigenvector `(8, -1, -1, -1, -1, -1, -1, -1, -1)` with zero total
   sum and exact apex eigenvalue `9 * w_s`.
3. `8:1` apex-to-base amplitude step-up (`64:1` squared power concentration at the apex).
4. Exact `Z_3` `120°`-triad phase cancellation `cos θ + cos(θ + 2π/3) + cos(θ + 4π/3) = 0`.
-/

namespace UHFT.H4C4vPyramidWaveSorting

/-- For any mode `v : Fin 9 → ℝ` whose 8 base nodes sum to zero (`C_{4v}` transverse subspace),
    the apex coupling `w_s * ∑_{i : Fin 8} v i.castSucc` vanishes identically. -/
theorem c4v_transverse_apex_decoupling
    (v : Fin 9 → ℝ) (w_s : ℝ)
    (h_trans : (∑ i : Fin 8, v i.castSucc) = 0) :
    w_s * (∑ i : Fin 8, v i.castSucc) = 0 := by
  rw [h_trans, mul_zero]

/-- Canonical `A_1` axial breathing vector on the `8+1` concave pyramid:
    8 base nodes at `-1`, central apex (index `8`) at `+8`. -/
def axialBreathingVec (i : Fin 9) : ℝ :=
  if i.val = 8 then 8 else -1

/-- The `A_1` axial breathing vector has zero total sum (`8 + 8*(-1) = 0`), is orthogonal to
    the uniform ground mode, and yields exact apex Laplacian action `9 * w_s * 8`. -/
theorem c4v_axial_breathing_eigenmode (w_s : ℝ) :
    (∑ i : Fin 9, axialBreathingVec i) = 0 ∧
      8 * w_s * axialBreathingVec ⟨8, by omega⟩ -
        w_s * (∑ i : Fin 8, axialBreathingVec i.castSucc) =
      (9 * w_s) * axialBreathingVec ⟨8, by omega⟩ := by
  have hsum9 : (∑ i : Fin 9, axialBreathingVec i) = 0 := by
    simp [Fin.sum_univ_succ, axialBreathingVec]; norm_num
  have hsum8 : (∑ i : Fin 8, axialBreathingVec i.castSucc) = -8 := by
    simp [Fin.sum_univ_succ, axialBreathingVec]; norm_num
  have hapex : axialBreathingVec ⟨8, by omega⟩ = 8 := rfl
  refine ⟨hsum9, ?_⟩
  rw [hsum8, hapex]
  ring

/-- The `8:1` apex-to-base amplitude step-up yields a `64:1` squared energy concentration
    ratio at the pyramid apex relative to each base node. -/
theorem c4v_apex_64x_power_concentration :
    (axialBreathingVec ⟨8, by omega⟩) ^ 2 / (axialBreathingVec ⟨0, by omega⟩) ^ 2 = 64 := by
  simp [axialBreathingVec]; norm_num

/-- Exact `Z_3` `120°`-triad phase cancellation:
    `cos θ + cos(θ + 2π/3) + cos(θ + 4π/3) = 0` for all `θ : ℝ`. -/
theorem z3_triad_phase_cancellation (θ : ℝ) :
    Real.cos θ + Real.cos (θ + 2 * Real.pi / 3) + Real.cos (θ + 4 * Real.pi / 3) = 0 := by
  rw [Real.cos_add, Real.cos_add]
  have h4 : (4 : ℝ) * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 := by ring
  rw [h4, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have h23 : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h23, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  rw [hcos]
  ring

#print axioms c4v_transverse_apex_decoupling
#print axioms c4v_axial_breathing_eigenmode
#print axioms c4v_apex_64x_power_concentration
#print axioms z3_triad_phase_cancellation

end UHFT.H4C4vPyramidWaveSorting
