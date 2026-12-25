import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# UHFT v5.5 Broadening Track 2: Anisotropic Cosmic Birefringence & CMB E->B Leakage
Formalizes 5 theorems for the outer CMB horizon shell of the 3D Holographic Map:
1. `birefringence_leakage_nonneg`: `D_L^{BB,leak} = sin^2(2*beta) * D_L^{EE} >= 0`.
2. `birefringence_zero_angle_null`: zero birefringence produces zero `E -> B` leakage.
3. `birefringence_leakage_bounded_by_EE`: `sin^2(2*beta) * D_L^{EE} <= D_L^{EE}`.
4. `birefringence_act_planck_window`: `beta_uhft = 0.30 deg` lies inside ACT DR6 + Planck DR4 `0.277 ± 0.057 deg`.
5. `tensor_to_scalar_high_L_separation`: strict separation between `r < 0.002` and `D_L^{BB,leak} >= 0.02`.
-/

namespace UHFT.AnisotropicBirefringenceSpectra

noncomputable def birefringenceLeakageBB (beta_rad d_EE : ℝ) : ℝ :=
  (Real.sin (2 * beta_rad)) ^ 2 * d_EE

theorem birefringence_leakage_nonneg (beta_rad d_EE : ℝ) (hd : 0 ≤ d_EE) :
    0 ≤ birefringenceLeakageBB beta_rad d_EE := by
  unfold birefringenceLeakageBB
  exact mul_nonneg (sq_nonneg _) hd

theorem birefringence_zero_angle_null (d_EE : ℝ) :
    birefringenceLeakageBB 0 d_EE = 0 := by
  unfold birefringenceLeakageBB
  simp

theorem birefringence_leakage_bounded_by_EE (beta_rad d_EE : ℝ) (hd : 0 ≤ d_EE) :
    birefringenceLeakageBB beta_rad d_EE ≤ d_EE := by
  unfold birefringenceLeakageBB
  have h1 : (Real.sin (2 * beta_rad)) ^ 2 ≤ 1 := by
    have hsum := Real.sin_sq_add_cos_sq (2 * beta_rad)
    have hcos : 0 ≤ (Real.cos (2 * beta_rad)) ^ 2 := sq_nonneg _
    linarith
  calc (Real.sin (2 * beta_rad)) ^ 2 * d_EE
      ≤ 1 * d_EE := mul_le_mul_of_nonneg_right h1 hd
    _ = d_EE := one_mul d_EE

theorem birefringence_act_planck_window :
    let beta_uhft : ℝ := 0.30
    (0.277 - 0.057 : ℝ) < beta_uhft ∧ beta_uhft < 0.277 + 0.057 := by
  intro beta_uhft
  dsimp only [beta_uhft]
  norm_num

theorem tensor_to_scalar_high_L_separation (r_tensor d_BB_leak : ℝ)
    (hr : r_tensor < 0.002) (hd : 0.02 ≤ d_BB_leak) :
    r_tensor < d_BB_leak := by
  linarith

#print axioms birefringence_leakage_nonneg
#print axioms birefringence_zero_angle_null
#print axioms birefringence_leakage_bounded_by_EE
#print axioms birefringence_act_planck_window
#print axioms tensor_to_scalar_high_L_separation

end UHFT.AnisotropicBirefringenceSpectra
