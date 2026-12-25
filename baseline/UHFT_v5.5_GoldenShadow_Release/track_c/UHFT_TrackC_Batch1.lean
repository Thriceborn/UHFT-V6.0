import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace UHFT.TrackCBatch1

/-! ### Part 1: 3×3 Mirror-Odd A₂'' Quotient Matrix Q_{A₂''} -/

/-- Exact 3×3 mirror-odd A₂'' quotient Laplacian Q_{A₂''} of C₂₆(D₃ₕ)
    projected onto the antisymmetric orbit basis {O₀, O₁, O₂}. -/
noncomputable def Q_A2_double_prime : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3, -Real.sqrt 3, 0; -Real.sqrt 3, 3, -Real.sqrt 2; 0, -Real.sqrt 2, 2]

/-- 1. Symmetry of the mirror-odd quotient matrix Q_{A₂''}. -/
theorem Q_A2_double_prime_symm :
    Q_A2_double_prime.transpose = Q_A2_double_prime := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- 2. Exact trace: Tr(Q_{A₂''}) = 8. -/
theorem Q_A2_double_prime_trace :
    Matrix.trace Q_A2_double_prime = 8 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Q_A2_double_prime]
  norm_num

/-- 3. Exact determinant: det(Q_{A₂''}) = 6. -/
theorem Q_A2_double_prime_det :
    Q_A2_double_prime.det = 6 := by
  rw [Matrix.det_fin_three]
  simp [Q_A2_double_prime]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  simp only [h3, h2]
  norm_num

/-- 4. Characteristic polynomial: det(ν I₃ - Q_{A₂''}) = ν³ - 8ν² + 16ν - 6. -/
theorem Q_A2_double_prime_charpoly (ν : ℝ) :
    (ν • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Q_A2_double_prime).det =
      ν ^ 3 - 8 * ν ^ 2 + 16 * ν - 6 := by
  rw [Matrix.det_fin_three]
  simp [Q_A2_double_prime, Matrix.one_apply]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  simp only [h3, h2]
  ring

/-! ### Part 2: ℤ₃ Triadic Phase Cancellation -/

/-- Primitive cube root of unity ω = -1/2 + (√3 / 2) i. -/
noncomputable def omega_z3 : ℂ :=
  ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- 6. Triadic phase cancellation: 1 + ω + ω² = 0. -/
theorem z3_phase_cancellation :
    1 + omega_z3 + omega_z3 ^ 2 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [omega_z3, sq, Complex.mul_re]
    nlinarith
  · simp [omega_z3, sq, Complex.mul_im]
    ring

/-- 5. Periodicity of the ℤ₃ phase generator: ω³ = 1. -/
theorem z3_omega_cube_eq_one :
    omega_z3 ^ 3 = 1 := by
  calc omega_z3 ^ 3 = (omega_z3 - 1) * (1 + omega_z3 + omega_z3 ^ 2) + 1 := by ring
    _ = (omega_z3 - 1) * 0 + 1 := by rw [z3_phase_cancellation]
    _ = 1 := by ring

/-! ### Part 3: 9×9 (8+1) Concave Pyramid Laplacian L̃₉(w_s) -/

/-- Exact 9×9 weighted graph Laplacian L̃₉(w_s) of the 8+1 C₄ᵥ concave pyramid.
    Node 0 is the Apex A (coupled to nodes 1..8 with slant weight w_s).
    Nodes 1..8 form the 8-node base cycle with perimeter weight 1. -/
def L9_pyramid (w_s : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j =>
    if i = 0 then
      if j = 0 then 8 * w_s else -w_s
    else if j = 0 then
      -w_s
    else if i = j then
      2 + w_s
    else if (i.val - 1 + 1) % 8 = j.val - 1 ∨ (j.val - 1 + 1) % 8 = i.val - 1 then
      -1
    else
      0

/-- 7. Zero-frequency uniform ground mode: L̃₉(w_s) · (1,…,1)ᵀ = 0. -/
theorem L9_uniform_zero_mode (w_s : ℝ) :
    (L9_pyramid w_s).mulVec (fun _ => 1) = 0 := by
  ext i
  fin_cases i <;>
    simp [L9_pyramid, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    norm_num <;>
    ring

/-- 8. Axial apex-focusing eigenmode v_axial = (8, -1, …, -1)ᵀ with eigenvalue ν̃₈ = 9 w_s. -/
theorem L9_axial_eigenvector (w_s : ℝ) :
    let v_axial : Fin 9 → ℝ := fun i => if i = 0 then 8 else -1
    (L9_pyramid w_s).mulVec v_axial = (9 * w_s) • v_axial := by
  ext i
  fin_cases i <;>
    simp [L9_pyramid, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    norm_num <;>
    ring

/-- 9. Transverse apex nulling: any base-balanced vector (v₀ = 0, ∑_{i=1}^8 vᵢ = 0)
    produces zero amplitude at Apex A under L̃₉(w_s). -/
theorem L9_transverse_apex_zero (w_s : ℝ) (v : Fin 9 → ℝ)
    (hv0 : v 0 = 0)
    (h_bal : v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 = 0) :
    (L9_pyramid w_s).mulVec v 0 = 0 := by
  simp [L9_pyramid, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hv0]
  linear_combination -w_s * h_bal

/-- 10. Corner-vs-midpoint radial breathing shear eigenmode (ν̃₇ = 4 + w_s)
    with eigenvector v_shear = (0, 1, -1, 1, -1, 1, -1, 1, -1)ᵀ. -/
theorem L9_a1_shear_eigenvector (w_s : ℝ) :
    let v_shear : Fin 9 → ℝ :=
      fun i => if i = 0 then 0 else if i.val % 2 = 1 then 1 else -1
    (L9_pyramid w_s).mulVec v_shear = (4 + w_s) • v_shear := by
  ext i
  fin_cases i <;>
    simp [L9_pyramid, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    norm_num <;>
    ring

#print axioms Q_A2_double_prime_symm
#print axioms Q_A2_double_prime_trace
#print axioms Q_A2_double_prime_det
#print axioms Q_A2_double_prime_charpoly
#print axioms z3_omega_cube_eq_one
#print axioms z3_phase_cancellation
#print axioms L9_uniform_zero_mode
#print axioms L9_axial_eigenvector
#print axioms L9_transverse_apex_zero
#print axioms L9_a1_shear_eigenvector

end UHFT.TrackCBatch1
