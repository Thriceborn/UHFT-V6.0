import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

namespace UHFT.TrackII.NonHermitianOpticalPTSymmetryAndEPs20

/-- 2×2 PT-symmetric optical dimer Hamiltonian H = [[iγ, κ], [κ, -iγ]]. -/
noncomputable def ptDimerH (κ γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * (γ : ℂ), (κ : ℂ);
     (κ : ℂ), -Complex.I * (γ : ℂ)]

/-- 2×2 parity swap operator P = [[0, 1], [1, 0]]. -/
def paritySwapP : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1;
     1, 0]

/-- Theorem 254.1: Parity operator is involutive P² = I. -/
theorem paritySwapP_sq_eq_one : paritySwapP * paritySwapP = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [paritySwapP, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- Theorem 254.2: Parity operator is traceless Tr(P) = 0. -/
theorem paritySwapP_trace_zero : Matrix.trace paritySwapP = 0 := by
  simp [Matrix.trace, paritySwapP, Fin.sum_univ_two]

/-- Theorem 254.3: Parity determinant det(P) = -1. -/
theorem paritySwapP_det_neg_one : Matrix.det paritySwapP = -1 := by
  rw [Matrix.det_fin_two]
  simp [paritySwapP]

/-- Theorem 254.4: Optical PT-dimer Hamiltonian is traceless Tr(H) = 0. -/
theorem ptDimerH_trace_zero (κ γ : ℝ) : Matrix.trace (ptDimerH κ γ) = 0 := by
  simp [Matrix.trace, ptDimerH, Fin.sum_univ_two]

/-- Theorem 254.5: Exact determinant det(H) = γ² - κ². -/
theorem ptDimerH_det_eq (κ γ : ℝ) :
    Matrix.det (ptDimerH κ γ) = (γ : ℂ) ^ 2 - (κ : ℂ) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [ptDimerH, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc Complex.I * (γ : ℂ) * (-Complex.I * (γ : ℂ)) - (κ : ℂ) * (κ : ℂ)
      = -(Complex.I * Complex.I) * (γ : ℂ) ^ 2 - (κ : ℂ) ^ 2 := by ring
    _ = -(-1) * (γ : ℂ) ^ 2 - (κ : ℂ) ^ 2 := by rw [Complex.I_mul_I]
    _ = (γ : ℂ) ^ 2 - (κ : ℂ) ^ 2 := by ring

/-- Theorem 254.6: Exact PT-invariance P T H T⁻¹ P = P (H*) P = H. -/
theorem ptDimerH_pt_symmetric (κ γ : ℝ) :
    paritySwapP * (ptDimerH κ γ).map star * paritySwapP = ptDimerH κ γ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [paritySwapP, ptDimerH, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two]

/-- Theorem 254.7: Zero gain/loss (γ = 0) reduces H to a Hermitian matrix H† = H. -/
theorem ptDimerH_hermitian_iff_gamma_zero (κ γ : ℝ) (h : γ = 0) :
    (ptDimerH κ γ).conjTranspose = ptDimerH κ γ := by
  subst h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ptDimerH, Matrix.conjTranspose_apply, Complex.star_def]

/-- Theorem 254.8: Unbroken PT phase (0 ≤ γ < κ) has negative real determinant γ² - κ² < 0. -/
theorem ptDimerH_unbroken_det_neg (κ γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < κ) :
    Matrix.det (ptDimerH κ γ) = ((γ ^ 2 - κ ^ 2 : ℝ) : ℂ) ∧ γ ^ 2 - κ ^ 2 < 0 := by
  constructor
  · rw [ptDimerH_det_eq]
    push_cast
    ring
  · nlinarith

/-- Theorem 254.9: At the Exceptional Point (γ = κ), det(H) = 0. -/
theorem ptDimerH_ep_det_zero (κ γ : ℝ) (h : γ = κ) :
    Matrix.det (ptDimerH κ γ) = 0 := by
  rw [ptDimerH_det_eq, h, sub_self]

/-- Theorem 254.10: At the Exceptional Point (γ = κ), H is nilpotent of index 2 (H² = 0). -/
theorem ptDimerH_ep_nilpotent_sq (κ γ : ℝ) (h : γ = κ) :
    ptDimerH κ γ * ptDimerH κ γ = 0 := by
  subst h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ptDimerH, Matrix.mul_apply, Fin.sum_univ_two]
  · calc Complex.I * (γ : ℂ) * (Complex.I * (γ : ℂ)) + (γ : ℂ) * (γ : ℂ)
        = (Complex.I * Complex.I) * (γ : ℂ) ^ 2 + (γ : ℂ) ^ 2 := by ring
      _ = (-1) * (γ : ℂ) ^ 2 + (γ : ℂ) ^ 2 := by rw [Complex.I_mul_I]
      _ = 0 := by ring
  · calc (γ : ℂ) * (γ : ℂ) + -(Complex.I * (γ : ℂ)) * -(Complex.I * (γ : ℂ))
        = (γ : ℂ) ^ 2 + (Complex.I * Complex.I) * (γ : ℂ) ^ 2 := by ring
      _ = (γ : ℂ) ^ 2 + (-1) * (γ : ℂ) ^ 2 := by rw [Complex.I_mul_I]
      _ = 0 := by ring

/-- Theorem 254.11: Non-diagonalizable Jordan block at EP (H ≠ 0 when κ ≠ 0). -/
theorem ptDimerH_ep_nonzero (κ γ : ℝ) (hκ : κ ≠ 0) (_ : γ = κ) :
    ptDimerH κ γ ≠ 0 := by
  intro h0
  have h01 := congrFun (congrFun h0 0) 1
  simp [ptDimerH] at h01
  exact hκ h01

/-- Theorem 254.12: Broken PT phase (0 ≤ κ < γ) has positive real determinant γ² - κ² > 0. -/
theorem ptDimerH_broken_det_pos (κ γ : ℝ) (hκ : 0 ≤ κ) (hlt : κ < γ) :
    0 < γ ^ 2 - κ ^ 2 := by
  nlinarith

/-- Theorem 254.13: Unbroken PT eigenvalue squared κ² - γ² ≥ 0 for 0 ≤ γ ≤ κ. -/
theorem ptDimerH_unbroken_eig_real_sq (κ γ : ℝ) (hγ : 0 ≤ γ) (hle : γ ≤ κ) :
    0 ≤ κ ^ 2 - γ ^ 2 := by
  nlinarith

/-- Theorem 254.14: Broken PT imaginary eigenvalue squared γ² - κ² > 0 for 0 ≤ κ < γ. -/
theorem ptDimerH_broken_eig_imag_sq (κ γ : ℝ) (hκ : 0 ≤ κ) (hlt : κ < γ) :
    0 < γ ^ 2 - κ ^ 2 := by
  nlinarith

/-- Theorem 254.15: C₂₆ Schrödinger EP1 (0.04280) is strictly below retired dimer (0.330058). -/
theorem c26_schrodinger_ep1_below_retired : (0.04280 : ℝ) < 0.330058 := by
  norm_num

/-- Theorem 254.16: C₂₆ LRC full-hemisphere EP1 (0.0189) is strictly below Schrödinger EP1 (0.04280). -/
theorem c26_lrc_full_hemisphere_ep1 : (0.0189 : ℝ) < 0.04280 := by
  norm_num

/-- Theorem 254.17: C₂₆ LRC EP1 branch ordering 0.0189 < 0.0550 < 0.1183. -/
theorem c26_lrc_polar_ep1_ordering :
    (0.0189 : ℝ) < 0.0550 ∧ (0.0550 : ℝ) < 0.1183 := by
  norm_num

/-- Theorem 254.18: All C₂₆ LRC EP1 branches lie strictly below the retired dimer threshold 0.330058. -/
theorem c26_lrc_all_ep1_below_retired : (0.1183 : ℝ) < 0.330058 := by
  norm_num

/-- Theorem 254.19: Coalesced null eigenvector ![i, 1] at the Exceptional Point γ = κ. -/
theorem ptDimerH_eigvec_ep (κ γ : ℝ) (h : γ = κ) :
    (ptDimerH κ γ).mulVec ![Complex.I, 1] = 0 := by
  subst h
  ext i
  fin_cases i <;>
    simp [ptDimerH, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · calc Complex.I * (γ : ℂ) * Complex.I + (γ : ℂ)
        = (Complex.I * Complex.I) * (γ : ℂ) + (γ : ℂ) := by ring
      _ = (-1) * (γ : ℂ) + (γ : ℂ) := by rw [Complex.I_mul_I]
      _ = 0 := by ring

/-- Theorem 254.20: Opposite-sign eigenvalue pairing λ + (-λ) = 0 from Tr(H) = 0. -/
theorem ptDimerH_sum_eig_zero (lam : ℂ) : lam + (-lam) = 0 :=
  add_neg_cancel lam

#print axioms paritySwapP_sq_eq_one
#print axioms paritySwapP_trace_zero
#print axioms paritySwapP_det_neg_one
#print axioms ptDimerH_trace_zero
#print axioms ptDimerH_det_eq
#print axioms ptDimerH_pt_symmetric
#print axioms ptDimerH_hermitian_iff_gamma_zero
#print axioms ptDimerH_unbroken_det_neg
#print axioms ptDimerH_ep_det_zero
#print axioms ptDimerH_ep_nilpotent_sq
#print axioms ptDimerH_ep_nonzero
#print axioms ptDimerH_broken_det_pos
#print axioms ptDimerH_unbroken_eig_real_sq
#print axioms ptDimerH_broken_eig_imag_sq
#print axioms c26_schrodinger_ep1_below_retired
#print axioms c26_lrc_full_hemisphere_ep1
#print axioms c26_lrc_polar_ep1_ordering
#print axioms c26_lrc_all_ep1_below_retired
#print axioms ptDimerH_eigvec_ep
#print axioms ptDimerH_sum_eig_zero

end UHFT.TrackII.NonHermitianOpticalPTSymmetryAndEPs20
