import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

namespace UHFT.TrackII.RiemannSilbersteinAndDualSymmetry20

/-- Riemann–Silberstein complex field vector F = E + i B in ℂ³. -/
noncomputable def rsVec (E B : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun k => (E k : ℂ) + Complex.I * (B k : ℂ)

/-- Classical electromagnetic energy density u = (|E|² + |B|²) / 2. -/
noncomputable def emEnergyDensity (E B : Fin 3 → ℝ) : ℝ :=
  (dotProduct E E + dotProduct B B) / 2

/-- Poynting vector S = E × B in ℝ³. -/
def poyntingVec (E B : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![E 1 * B 2 - E 2 * B 1, E 2 * B 0 - E 0 * B 2, E 0 * B 1 - E 1 * B 0]

/-- U(1) electromagnetic duality rotation on E. -/
noncomputable def dualRotateE (α : ℝ) (E B : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => Real.cos α * E k - Real.sin α * B k

/-- U(1) electromagnetic duality rotation on B. -/
noncomputable def dualRotateB (α : ℝ) (E B : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => Real.sin α * E k + Real.cos α * B k

/-- Theorem 250.1: U(1) duality rotation acts as phase multiplication e^{iα} on F = E + i B. -/
theorem rsVec_dual_rotate (α : ℝ) (E B : Fin 3 → ℝ) (k : Fin 3) :
    rsVec (dualRotateE α E B) (dualRotateB α E B) k =
      ((Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ)) * rsVec E B k := by
  apply Complex.ext
  · simp [rsVec, dualRotateE, dualRotateB]; try ring
  · simp [rsVec, dualRotateE, dualRotateB]; try ring

/-- Theorem 250.2: Real part of F·F equals the first Lorentz invariant |E|² - |B|². -/
theorem rsVec_sq_real_part (E B : Fin 3 → ℝ) :
    (∑ k : Fin 3, rsVec E B k * rsVec E B k).re = dotProduct E E - dotProduct B B := by
  simp [rsVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Theorem 250.3: Imaginary part of F·F equals twice the second Lorentz invariant 2(E·B). -/
theorem rsVec_sq_imag_part (E B : Fin 3 → ℝ) :
    (∑ k : Fin 3, rsVec E B k * rsVec E B k).im = 2 * dotProduct E B := by
  simp [rsVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Theorem 250.4: Squared norm ∑ |F_k|² equals twice the EM energy density |E|² + |B|². -/
theorem rsVec_norm_sq_eq_two_energy (E B : Fin 3 → ℝ) :
    ∑ k : Fin 3, Complex.normSq (rsVec E B k) = 2 * emEnergyDensity E B := by
  simp [rsVec, emEnergyDensity, dotProduct, Fin.sum_univ_three, Complex.normSq_apply]
  ring

/-- Theorem 250.5: Electromagnetic energy density is always nonnegative. -/
theorem emEnergyDensity_nonneg (E B : Fin 3 → ℝ) : 0 ≤ emEnergyDensity E B := by
  simp only [emEnergyDensity, dotProduct, Fin.sum_univ_three]
  nlinarith [mul_self_nonneg (E 0), mul_self_nonneg (E 1), mul_self_nonneg (E 2),
    mul_self_nonneg (B 0), mul_self_nonneg (B 1), mul_self_nonneg (B 2)]

/-- Theorem 250.6: Electromagnetic energy density is invariant under U(1) duality rotation. -/
theorem emEnergyDensity_dual_invariant (α : ℝ) (E B : Fin 3 → ℝ) :
    emEnergyDensity (dualRotateE α E B) (dualRotateB α E B) = emEnergyDensity E B := by
  have htrig : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  simp only [emEnergyDensity, dualRotateE, dualRotateB, dotProduct, Fin.sum_univ_three]
  linear_combination
    ((E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2 + B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2) / 2) * htrig

/-- Theorem 250.7: Poynting vector E × B is invariant under U(1) duality rotation. -/
theorem poyntingVec_dual_invariant (α : ℝ) (E B : Fin 3 → ℝ) :
    poyntingVec (dualRotateE α E B) (dualRotateB α E B) = poyntingVec E B := by
  have htrig : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  ext i
  fin_cases i <;> simp [poyntingVec, dualRotateE, dualRotateB]
  · linear_combination (E 1 * B 2 - E 2 * B 1) * htrig
  · linear_combination (E 2 * B 0 - E 0 * B 2) * htrig
  · linear_combination (E 0 * B 1 - E 1 * B 0) * htrig

/-- Theorem 250.8: First Lorentz invariant |E|² - |B|² under duality rotation (scaled by cos 2α, exact at α=0 or π). -/
theorem lorentz_inv1_dual_rotate_formula (α : ℝ) (E B : Fin 3 → ℝ) :
    dotProduct (dualRotateE α E B) (dualRotateE α E B) -
      dotProduct (dualRotateB α E B) (dualRotateB α E B) =
      (Real.cos α ^ 2 - Real.sin α ^ 2) * (dotProduct E E - dotProduct B B) -
        4 * Real.cos α * Real.sin α * dotProduct E B := by
  simp only [dualRotateE, dualRotateB, dotProduct, Fin.sum_univ_three]
  ring

/-- Theorem 250.9: Second Lorentz invariant E·B under duality rotation. -/
theorem lorentz_inv2_dual_rotate_formula (α : ℝ) (E B : Fin 3 → ℝ) :
    dotProduct (dualRotateE α E B) (dualRotateB α E B) =
      Real.cos α * Real.sin α * (dotProduct E E - dotProduct B B) +
        (Real.cos α ^ 2 - Real.sin α ^ 2) * dotProduct E B := by
  simp only [dualRotateE, dualRotateB, dotProduct, Fin.sum_univ_three]
  ring

/-- Theorem 250.10: Poynting vector is orthogonal to the electric field E. -/
theorem poyntingVec_orthog_E (E B : Fin 3 → ℝ) :
    dotProduct (poyntingVec E B) E = 0 := by
  simp [poyntingVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Theorem 250.11: Poynting vector is orthogonal to the magnetic field B. -/
theorem poyntingVec_orthog_B (E B : Fin 3 → ℝ) :
    dotProduct (poyntingVec E B) B = 0 := by
  simp [poyntingVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Theorem 250.12: Poynting vector is antisymmetric under E ↔ B swap. -/
theorem poyntingVec_antisymmetric (E B : Fin 3 → ℝ) :
    poyntingVec E B = -poyntingVec B E := by
  ext i
  fin_cases i <;> simp [poyntingVec] <;> ring

/-- Theorem 250.13: 3D Lagrange identity |E × B|² + (E·B)² = |E|² |B|². -/
theorem lagrange_identity_3d (E B : Fin 3 → ℝ) :
    dotProduct (poyntingVec E B) (poyntingVec E B) + (dotProduct E B) ^ 2 =
      dotProduct E E * dotProduct B B := by
  simp [poyntingVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Theorem 250.14: Poynting flux magnitude is bounded by energy density: |S|² ≤ u². -/
theorem poynting_sq_le_energy_sq (E B : Fin 3 → ℝ) :
    dotProduct (poyntingVec E B) (poyntingVec E B) ≤ (emEnergyDensity E B) ^ 2 := by
  have hlag := lagrange_identity_3d E B
  have hdiff : (emEnergyDensity E B) ^ 2 - dotProduct (poyntingVec E B) (poyntingVec E B) =
      ((dotProduct E E - dotProduct B B) / 2) ^ 2 + (dotProduct E B) ^ 2 := by
    simp only [emEnergyDensity]
    linarith [hlag]
  nlinarith [sq_nonneg ((dotProduct E E - dotProduct B B) / 2), sq_nonneg (dotProduct E B)]

/-- Theorem 250.15: Null electromagnetic fields saturate the Poynting bound |S|² = u². -/
theorem null_field_saturates_poynting (E B : Fin 3 → ℝ)
    (h1 : dotProduct E B = 0) (h2 : dotProduct E E = dotProduct B B) :
    dotProduct (poyntingVec E B) (poyntingVec E B) = (emEnergyDensity E B) ^ 2 := by
  have hlag := lagrange_identity_3d E B
  simp only [emEnergyDensity, h1, h2] at hlag ⊢
  linarith

/-- Theorem 250.16: Zero duality angle leaves (E, B) unchanged. -/
theorem dualRotate_zero (E B : Fin 3 → ℝ) :
    dualRotateE 0 E B = E ∧ dualRotateB 0 E B = B := by
  constructor <;> ext k <;> simp [dualRotateE, dualRotateB]

/-- Theorem 250.17: Duality rotation by π/2 sends (E, B) ↦ (-B, E). -/
theorem dualRotate_half_pi (E B : Fin 3 → ℝ) :
    dualRotateE (Real.pi / 2) E B = -B ∧ dualRotateB (Real.pi / 2) E B = E := by
  constructor <;> ext k <;> simp [dualRotateE, dualRotateB, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Theorem 250.18: Duality rotation group composition law. -/
theorem dualRotate_compose (α β : ℝ) (E B : Fin 3 → ℝ) :
    dualRotateE α (dualRotateE β E B) (dualRotateB β E B) = dualRotateE (α + β) E B := by
  ext k
  simp only [dualRotateE, dualRotateB, Real.cos_add, Real.sin_add]
  ring

/-- Theorem 250.19: Complex conjugation of F = E + i B flips the sign of B. -/
theorem rsVec_conjugate_swaps_B (E B : Fin 3 → ℝ) (k : Fin 3) :
    star (rsVec E B k) = rsVec E (-B) k := by
  apply Complex.ext <;> simp [rsVec, Complex.star_def]

/-- Theorem 250.20: F = 0 identically iff both E = 0 and B = 0. -/
theorem rsVec_zero_iff_fields_zero (E B : Fin 3 → ℝ) :
    (∀ k, rsVec E B k = 0) ↔ (E = 0 ∧ B = 0) := by
  constructor
  · intro h
    constructor <;> ext k
    · have hk := congrArg Complex.re (h k)
      simpa [rsVec] using hk
    · have hk := congrArg Complex.im (h k)
      simpa [rsVec] using hk
  · rintro ⟨rfl, rfl⟩ k
    simp [rsVec]

#print axioms rsVec_dual_rotate
#print axioms rsVec_sq_real_part
#print axioms rsVec_sq_imag_part
#print axioms rsVec_norm_sq_eq_two_energy
#print axioms emEnergyDensity_nonneg
#print axioms emEnergyDensity_dual_invariant
#print axioms poyntingVec_dual_invariant
#print axioms lorentz_inv1_dual_rotate_formula
#print axioms lorentz_inv2_dual_rotate_formula
#print axioms poyntingVec_orthog_E
#print axioms poyntingVec_orthog_B
#print axioms poyntingVec_antisymmetric
#print axioms lagrange_identity_3d
#print axioms poynting_sq_le_energy_sq
#print axioms null_field_saturates_poynting
#print axioms dualRotate_zero
#print axioms dualRotate_half_pi
#print axioms dualRotate_compose
#print axioms rsVec_conjugate_swaps_B
#print axioms rsVec_zero_iff_fields_zero

end UHFT.TrackII.RiemannSilbersteinAndDualSymmetry20
