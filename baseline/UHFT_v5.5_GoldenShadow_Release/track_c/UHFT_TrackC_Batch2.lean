import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace UHFT.TrackCBatch2

/-! ### Part 1: 10-Node (9+1) Centered Observer Axial Hamiltonian M_{A₁} -/

/-- Reduced 3×3 axial A₁ Hamiltonian M_{A₁}(w_s, w_b, w_a) of L̃₁₀
    in the orthonormal basis {e_A, e_O, e_B}. -/
noncomputable def M_A1 (w_s w_b w_a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    match i, j with
    | 0, 0 => 8 * w_s + w_a
    | 0, 1 => -w_a
    | 0, 2 => -Real.sqrt 8 * w_s
    | 1, 0 => -w_a
    | 1, 1 => 8 * w_b + w_a
    | 1, 2 => -Real.sqrt 8 * w_b
    | 2, 0 => -Real.sqrt 8 * w_s
    | 2, 1 => -Real.sqrt 8 * w_b
    | 2, 2 => w_s + w_b
    | _, _ => 0

/-- 11. Symmetry of the reduced axial Hamiltonian M_{A₁}. -/
theorem M_A1_symm (w_s w_b w_a : ℝ) :
    (M_A1 w_s w_b w_a).transpose = M_A1 w_s w_b w_a := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- 12. Zero-frequency ground mode (1, 1, √8)ᵀ of M_{A₁}. -/
theorem M_A1_zero_mode (w_s w_b w_a : ℝ) :
    let v_0 : Fin 3 → ℝ := fun i => match i with | 0 => 1 | 1 => 1 | 2 => Real.sqrt 8
    (M_A1 w_s w_b w_a).mulVec v_0 = 0 := by
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i <;>
    simp [M_A1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring_nf <;>
    try rw [h8] <;>
    ring

/-- 13. Uniform star-hub coupling (w_b = w_a = w): observer radial breathing
    eigenvector (-1, 9, -√8)ᵀ with eigenvalue λ_O = 10 w. -/
theorem M_A1_uniform_observer_mode (w_s w : ℝ) :
    let v_O : Fin 3 → ℝ := fun i => match i with | 0 => -1 | 1 => 9 | 2 => -Real.sqrt 8
    (M_A1 w_s w w).mulVec v_O = (10 * w) • v_O := by
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i <;>
    simp [M_A1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring_nf <;>
    try rw [h8] <;>
    ring

/-- 14. Uniform star-hub coupling (w_b = w_a = w): apex-focusing eigenvector
    (8, 0, -√8)ᵀ with eigenvalue λ_A = 9 w_s + w and exact observer null v_O = 0. -/
theorem M_A1_uniform_apex_mode (w_s w : ℝ) :
    let v_A : Fin 3 → ℝ := fun i => match i with | 0 => 8 | 1 => 0 | 2 => -Real.sqrt 8
    (M_A1 w_s w w).mulVec v_A = (9 * w_s + w) • v_A := by
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i <;>
    simp [M_A1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring_nf <;>
    try rw [h8] <;>
    ring

/-! ### Part 2: H₄ → C₄ᵥ Orthogonal Projection P_{4→3} & Kepler Geometry -/

/-- Golden ratio φ = (1 + √5) / 2. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- 4D-to-3D orthogonal projection matrix P_{4→3} mapping H₄ polytope coordinates
    onto the C₄ᵥ concave pyramid. -/
noncomputable def P_4to3 : Matrix (Fin 3) (Fin 4) ℝ :=
  fun i j =>
    match i, j with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => 1 / Real.sqrt phi
    | 2, 3 => 1 / phi
    | _, _ => 0

private lemma phi_pos : 0 < phi := by
  unfold phi
  have h : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith

private lemma phi_sq_eq : phi ^ 2 = phi + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold phi
  ring_nf
  rw [h5]
  ring

/-- 15. Row-orthonormality of the H₄ → C₄ᵥ projection: P_{4→3} · P_{4→3}ᵀ = I₃. -/
theorem P4to3_row_orthonormal :
    P_4to3 * P_4to3.transpose = 1 := by
  have hphi_pos : 0 < phi := phi_pos
  have hphi_ne : phi ≠ 0 := hphi_pos.ne'
  have hsqrt_phi_ne : Real.sqrt phi ≠ 0 := (Real.sqrt_pos.mpr hphi_pos).ne'
  have hsqrt_phi_sq : Real.sqrt phi ^ 2 = phi := Real.sq_sqrt hphi_pos.le
  have hphi_sq : phi ^ 2 = phi + 1 := phi_sq_eq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_4to3, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  field_simp [hphi_ne, hsqrt_phi_ne]
  nlinarith [hphi_sq, hsqrt_phi_sq]

/-- 16. Apex image under P_{4→3}: (0, 0, φ, 0)ᵀ ↦ (0, 0, √φ)ᵀ. -/
theorem P4to3_apex_image :
    let v_in : Fin 4 → ℝ := fun j => if j = 2 then phi else 0
    let v_out : Fin 3 → ℝ := fun i => if i = 2 then Real.sqrt phi else 0
    P_4to3.mulVec v_in = v_out := by
  have hphi_pos : 0 < phi := phi_pos
  have hsqrt_phi_ne : Real.sqrt phi ≠ 0 := (Real.sqrt_pos.mpr hphi_pos).ne'
  have hsqrt_phi_sq : Real.sqrt phi ^ 2 = phi := Real.sq_sqrt hphi_pos.le
  ext i
  fin_cases i <;>
    simp [P_4to3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  field_simp [hsqrt_phi_ne]
  rw [hsqrt_phi_sq]

/-- 17. Kepler right-triangle identity: 1² + (√φ)² = φ². -/
theorem kepler_triangle_pythagoras :
    1 ^ 2 + (Real.sqrt phi) ^ 2 = phi ^ 2 := by
  have hsqrt_phi_sq : Real.sqrt phi ^ 2 = phi := Real.sq_sqrt phi_pos.le
  rw [hsqrt_phi_sq, phi_sq_eq]
  ring

/-! ### Part 3: Minimal 5-Node D₃ₕ Triangular Bipyramid L₅ -/

/-- Exact 5×5 graph Laplacian L₅ = D - A of the 5-node D₃ₕ triangular bipyramid
    (0 = P_N, 1 = P_S, 2..4 = E₁..E₃). -/
def L5_bipyramid : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j =>
    match i, j with
    | 0, 0 => 3 | 1, 1 => 3
    | 2, 2 => 4 | 3, 3 => 4 | 4, 4 => 4
    | 0, 1 => 0 | 1, 0 => 0
    | _, _ => -1

/-- 18. Uniform zero-frequency ground mode of L₅: L₅ · (1, 1, 1, 1, 1)ᵀ = 0. -/
theorem L5_uniform_zero_mode :
    L5_bipyramid.mulVec (fun _ => 1) = 0 := by
  ext i
  fin_cases i <;>
    simp [L5_bipyramid, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    norm_num

/-- 19. Polar dipole A₂'' eigenmode (1, -1, 0, 0, 0)ᵀ with eigenvalue ν₁ = 3. -/
theorem L5_polar_dipole_mode :
    let v_dip : Fin 5 → ℝ := fun i => match i with | 0 => 1 | 1 => -1 | _ => 0
    L5_bipyramid.mulVec v_dip = (3 : ℝ) • v_dip := by
  ext i
  fin_cases i <;>
    simp [L5_bipyramid, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    norm_num

/-- 20. Radial breathing A₁' eigenmode (3, 3, -2, -2, -2)ᵀ with eigenvalue ν₄ = 5. -/
theorem L5_radial_breathing_mode :
    let v_rad : Fin 5 → ℝ := fun i => if i.val < 2 then 3 else -2
    L5_bipyramid.mulVec v_rad = (5 : ℝ) • v_rad := by
  ext i
  fin_cases i <;>
    simp [L5_bipyramid, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    norm_num

#print axioms M_A1_symm
#print axioms M_A1_zero_mode
#print axioms M_A1_uniform_observer_mode
#print axioms M_A1_uniform_apex_mode
#print axioms P4to3_row_orthonormal
#print axioms P4to3_apex_image
#print axioms kepler_triangle_pythagoras
#print axioms L5_uniform_zero_mode
#print axioms L5_polar_dipole_mode
#print axioms L5_radial_breathing_mode

end UHFT.TrackCBatch2
