import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

namespace UHFT.TrackII.Z3DiscreteTimeCrystalAndFloquet20

/-- Primitive cube root of unity ω = -1/2 + i √3 / 2 for ℤ₃ Floquet DTCs. -/
noncomputable def z3Omega : ℂ :=
  (-1 / 2 : ℝ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)

/-- Cyclic 3-phase Floquet shift operator C₃ on ℂ³. -/
def floquetShiftC3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 1;
     1, 0, 0;
     0, 1, 0]

/-- Orthogonal ℤ₃ Fourier eigenprojector P_k = (1/3)(I + ω⁻ᵏ C₃ + ω⁻²ᵏ C₃²). -/
noncomputable def z3Proj (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  let w : ℂ := z3Omega ^ (k : ℕ)
  (1 / 3 : ℂ) • (1 + (star w) • floquetShiftC3 + (star w) ^ 2 • (floquetShiftC3 * floquetShiftC3))

private lemma z3Omega_sq_add : 1 + z3Omega + z3Omega ^ 2 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [z3Omega, sq]
    linear_combination (-1 / 4 : ℝ) * h3
  · simp [z3Omega, sq]
    ring

private lemma z3Omega_cube : z3Omega ^ 3 = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [z3Omega, pow_three]
    nlinarith [h3]
  · simp [z3Omega, pow_three]
    ring_nf
    rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, h3]
    ring

/-- Theorem 245.1: Subharmonic 3T Floquet frequency lock (f_D / 3) * 3 = f_D. -/
theorem floquet_3T_subharmonic_freq (f_D : ℝ) : (f_D / 3) * 3 = f_D := by
  ring

/-- Theorem 245.2: Period tripling T < 3T for any positive Floquet drive period T > 0. -/
theorem floquet_T_to_3T_period_ratio (T : ℝ) (hT : 0 < T) : T < 3 * T := by
  linarith

/-- Theorem 245.3: ℤ₃ subharmonic frequency f_D/3 is strictly below ℤ₂ subharmonic f_D/2. -/
theorem z3_subharmonic_distinct_from_z2 (f_D : ℝ) (hf : 0 < f_D) :
    f_D / 3 < f_D / 2 := by
  linarith

/-- Theorem 245.4: L₇₉ conduction delay τ = 3T satisfies f_D τ = 3 when f_D T = 1. -/
theorem l79_delay_period_matching (f_D T τ : ℝ) (h1 : f_D * T = 1) (h2 : τ = 3 * T) :
    f_D * τ = 3 := by
  rw [h2]
  linear_combination 3 * h1

/-- Theorem 245.5: Explicit square C₃² of the cyclic shift operator. -/
theorem floquetShiftC3_sq :
    floquetShiftC3 * floquetShiftC3 =
      !![(0 : ℂ), 1, 0;
         0, 0, 1;
         1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [floquetShiftC3, Matrix.mul_apply, Fin.sum_univ_three]

/-- Theorem 245.6: Cyclic closure C₃³ = I. -/
theorem floquetShiftC3_cube_eq_one :
    floquetShiftC3 * floquetShiftC3 * floquetShiftC3 = 1 := by
  rw [floquetShiftC3_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [floquetShiftC3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

/-- Theorem 245.7: Cyclic shift C₃ is traceless (Tr C₃ = 0). -/
theorem floquetShiftC3_trace_zero : Matrix.trace floquetShiftC3 = 0 := by
  simp [Matrix.trace, floquetShiftC3, Fin.sum_univ_three]

/-- Theorem 245.8: Cyclic shift determinant det(C₃) = 1. -/
theorem floquetShiftC3_det_eq_one : Matrix.det floquetShiftC3 = 1 := by
  rw [Matrix.det_fin_three]
  simp [floquetShiftC3]

/-- Theorem 245.9: Cyclic shift is orthogonal/unitary C₃ᵀ C₃ = I. -/
theorem floquetShiftC3_orthogonal :
    floquetShiftC3.transpose * floquetShiftC3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [floquetShiftC3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

/-- Theorem 245.10: Uniform symmetric eigenvector C₃ (1, 1, 1) = 1 · (1, 1, 1). -/
theorem floquetShiftC3_eig_one :
    floquetShiftC3.mulVec ![1, 1, 1] = ![1, 1, 1] := by
  ext i
  fin_cases i <;> simp [floquetShiftC3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Theorem 245.11: Chiral ω-eigenvector C₃ (1, ω², ω) = ω · (1, ω², ω). -/
theorem floquetShiftC3_eig_omega :
    floquetShiftC3.mulVec ![1, z3Omega ^ 2, z3Omega] =
      z3Omega • ![1, z3Omega ^ 2, z3Omega] := by
  ext i
  fin_cases i <;> simp [floquetShiftC3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · exact z3Omega_cube
  · ring

/-- Theorem 245.12: Chiral ω²-eigenvector C₃ (1, ω, ω²) = ω² · (1, ω, ω²). -/
theorem floquetShiftC3_eig_omega_sq :
    floquetShiftC3.mulVec ![1, z3Omega, z3Omega ^ 2] =
      (z3Omega ^ 2) • ![1, z3Omega, z3Omega ^ 2] := by
  ext i
  fin_cases i <;> simp [floquetShiftC3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · exact z3Omega_cube
  · ring
  · calc z3Omega = 1 * z3Omega := (one_mul _).symm
      _ = z3Omega ^ 3 * z3Omega := by rw [z3Omega_cube]
      _ = z3Omega ^ 4 := by ring

/-- Theorem 245.13: Complex conjugate identity star(ω) = ω². -/
theorem z3_omega_conj_eq_sq : star z3Omega = z3Omega ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [z3Omega, sq, Complex.star_def]
    nlinarith [h3]
  · simp [z3Omega, sq, Complex.star_def]
    ring

/-- Theorem 245.14: ℤ₃ character orthogonality ⟨χ₀, χ₁⟩ = 1 + ω + ω² = 0. -/
theorem z3_character_orthogonality_01 : 1 + z3Omega + z3Omega ^ 2 = 0 :=
  z3Omega_sq_add

/-- Theorem 245.15: ℤ₃ character orthogonality ⟨χ₀, χ₂⟩ = 1 + ω² + ω⁴ = 0. -/
theorem z3_character_orthogonality_02 : 1 + z3Omega ^ 2 + z3Omega ^ 4 = 0 := by
  have h4 : z3Omega ^ 4 = z3Omega := by
    calc z3Omega ^ 4 = z3Omega ^ 3 * z3Omega := by ring
      _ = 1 * z3Omega := by rw [z3Omega_cube]
      _ = z3Omega := one_mul _
  rw [h4]
  linear_combination z3Omega_sq_add

/-- Theorem 245.16: ℤ₃ character orthogonality ⟨χ₁, χ₂⟩ = 1 + (ω·ω²) + (ω²·ω⁴) = 0? No: 1 + ω*star(ω²) + ω²*star(ω⁴) = 1 + ω² + ω = 0. -/
theorem z3_character_orthogonality_12 :
    1 + z3Omega * star (z3Omega ^ 2) + z3Omega ^ 2 * star (z3Omega ^ 4) = 0 := by
  have hstar : star z3Omega = z3Omega ^ 2 := z3_omega_conj_eq_sq
  have h1 : star (z3Omega ^ 2) = z3Omega := by
    rw [star_pow, hstar, ← pow_mul]
    calc z3Omega ^ 4 = z3Omega ^ 3 * z3Omega := by ring
      _ = 1 * z3Omega := by rw [z3Omega_cube]
      _ = z3Omega := one_mul _
  have h2 : star (z3Omega ^ 4) = z3Omega ^ 2 := by
    rw [star_pow, hstar]
    calc (z3Omega ^ 2) ^ 4 = (z3Omega ^ 3) ^ 2 * z3Omega ^ 2 := by ring
      _ = 1 ^ 2 * z3Omega ^ 2 := by rw [z3Omega_cube]
      _ = z3Omega ^ 2 := by ring
  rw [h1, h2]
  calc 1 + z3Omega * z3Omega + z3Omega ^ 2 * z3Omega ^ 2
      = 1 + z3Omega ^ 2 + z3Omega ^ 3 * z3Omega := by ring
    _ = 1 + z3Omega ^ 2 + 1 * z3Omega := by rw [z3Omega_cube]
    _ = 1 + z3Omega + z3Omega ^ 2 := by ring
    _ = 0 := z3Omega_sq_add

/-- Theorem 245.17: Completeness of ℤ₃ eigenprojectors P₀ + P₁ + P₂ = I. -/
theorem z3Proj_sum_eq_one : z3Proj 0 + z3Proj 1 + z3Proj 2 = 1 := by
  have hstar : star z3Omega = z3Omega ^ 2 := z3_omega_conj_eq_sq
  have hstar2 : star (z3Omega ^ 2) = z3Omega := by
    rw [star_pow, hstar]
    calc (z3Omega ^ 2) ^ 2 = z3Omega ^ 3 * z3Omega := by ring
      _ = 1 * z3Omega := by rw [z3Omega_cube]
      _ = z3Omega := one_mul _
  have hsum : 1 + z3Omega + z3Omega ^ 2 = 0 := z3Omega_sq_add
  have h4 : z3Omega ^ 4 = z3Omega := by
    calc z3Omega ^ 4 = z3Omega ^ 3 * z3Omega := by ring
      _ = 1 * z3Omega := by rw [z3Omega_cube]
      _ = z3Omega := one_mul _
  simp only [z3Proj, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    star_one, hstar, hstar2, one_smul]
  rw [← smul_add, ← smul_add]
  have hcoeff1 : (1 : ℂ) + z3Omega ^ 2 + z3Omega = 0 := by linear_combination hsum
  have hcoeff2 : (1 : ℂ) + z3Omega ^ 4 + z3Omega ^ 2 = 0 := by
    rw [h4]; linear_combination hsum
  have hmat :
      (1 + floquetShiftC3 + floquetShiftC3 * floquetShiftC3) +
      (1 + z3Omega ^ 2 • floquetShiftC3 + (z3Omega ^ 2) ^ 2 • (floquetShiftC3 * floquetShiftC3)) +
      (1 + z3Omega • floquetShiftC3 + z3Omega ^ 2 • (floquetShiftC3 * floquetShiftC3)) =
      (3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
        (1 + z3Omega ^ 2 + z3Omega) • floquetShiftC3 +
        (1 + z3Omega ^ 4 + z3Omega ^ 2) • (floquetShiftC3 * floquetShiftC3) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply]
    ring
  rw [hmat, hcoeff1, hcoeff2, zero_smul, zero_smul, add_zero, add_zero, smul_smul]
  norm_num

/-- Theorem 245.18: Idempotency of symmetric projector P₀² = P₀. -/
theorem z3Proj_idempotent_zero : z3Proj 0 * z3Proj 0 = z3Proj 0 := by
  simp only [z3Proj, Fin.val_zero, pow_zero, star_one, one_pow, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [floquetShiftC3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    norm_num

/-- Theorem 245.19: Idempotency of chiral projector P₁² = P₁. -/
theorem z3Proj_idempotent_one : z3Proj 1 * z3Proj 1 = z3Proj 1 := by
  have hstar : star z3Omega = z3Omega ^ 2 := z3_omega_conj_eq_sq
  have hcube : z3Omega ^ 3 = 1 := z3Omega_cube
  have hsq_sum : 1 + z3Omega + z3Omega ^ 2 = 0 := z3Omega_sq_add
  simp only [z3Proj, Fin.val_one, pow_one, hstar]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hpow3 : floquetShiftC3 * floquetShiftC3 * floquetShiftC3 = 1 := floquetShiftC3_cube_eq_one
  have hpow4 : (floquetShiftC3 * floquetShiftC3) * floquetShiftC3 = 1 := hpow3
  have hC2_C2 : (floquetShiftC3 * floquetShiftC3) * (floquetShiftC3 * floquetShiftC3) = floquetShiftC3 := by
    calc (floquetShiftC3 * floquetShiftC3) * (floquetShiftC3 * floquetShiftC3)
        = (floquetShiftC3 * floquetShiftC3 * floquetShiftC3) * floquetShiftC3 := by simp [Matrix.mul_assoc]
      _ = 1 * floquetShiftC3 := by rw [hpow3]
      _ = floquetShiftC3 := one_mul _
  have hC_C2 : floquetShiftC3 * (floquetShiftC3 * floquetShiftC3) = 1 := by
    rw [← Matrix.mul_assoc, hpow3]
  have h_expand :
      (1 + z3Omega ^ 2 • floquetShiftC3 + (z3Omega ^ 2) ^ 2 • (floquetShiftC3 * floquetShiftC3)) *
      (1 + z3Omega ^ 2 • floquetShiftC3 + (z3Omega ^ 2) ^ 2 • (floquetShiftC3 * floquetShiftC3)) =
      (3 : ℂ) • (1 + z3Omega ^ 2 • floquetShiftC3 + (z3Omega ^ 2) ^ 2 • (floquetShiftC3 * floquetShiftC3)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hC_C2, hpow4, hC2_C2, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply]
    have h4 : z3Omega ^ 4 = z3Omega := by
      calc z3Omega ^ 4 = z3Omega ^ 3 * z3Omega := by ring
        _ = 1 * z3Omega := by rw [hcube]
        _ = z3Omega := one_mul _
    have h6 : z3Omega ^ 6 = 1 := by
      calc z3Omega ^ 6 = (z3Omega ^ 3) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [hcube]
        _ = 1 := one_pow 2
    have h8 : z3Omega ^ 8 = z3Omega ^ 2 := by
      calc z3Omega ^ 8 = (z3Omega ^ 3) ^ 2 * z3Omega ^ 2 := by ring
        _ = 1 ^ 2 * z3Omega ^ 2 := by rw [hcube]
        _ = z3Omega ^ 2 := by ring
    ring_nf
    rw [h4, h6, h8]
    ring
  rw [h_expand, smul_smul]
  congr 1
  norm_num

/-- Theorem 245.20: Mutual orthogonality P₀ P₁ = 0. -/
theorem z3Proj_orthogonal_zero_one : z3Proj 0 * z3Proj 1 = 0 := by
  have hstar : star z3Omega = z3Omega ^ 2 := z3_omega_conj_eq_sq
  have hcube : z3Omega ^ 3 = 1 := z3Omega_cube
  have hsum : 1 + z3Omega + z3Omega ^ 2 = 0 := z3Omega_sq_add
  simp only [z3Proj, Fin.val_zero, Fin.val_one, pow_zero, pow_one, star_one, one_pow, one_smul, hstar]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hpow3 : floquetShiftC3 * floquetShiftC3 * floquetShiftC3 = 1 := floquetShiftC3_cube_eq_one
  have hC_C2 : floquetShiftC3 * (floquetShiftC3 * floquetShiftC3) = 1 := by
    rw [← Matrix.mul_assoc, hpow3]
  have hC2_C2 : (floquetShiftC3 * floquetShiftC3) * (floquetShiftC3 * floquetShiftC3) = floquetShiftC3 := by
    calc (floquetShiftC3 * floquetShiftC3) * (floquetShiftC3 * floquetShiftC3)
        = (floquetShiftC3 * floquetShiftC3 * floquetShiftC3) * floquetShiftC3 := by simp [Matrix.mul_assoc]
      _ = 1 * floquetShiftC3 := by rw [hpow3]
      _ = floquetShiftC3 := one_mul _
  have h_zero :
      (1 + floquetShiftC3 + floquetShiftC3 * floquetShiftC3) *
      (1 + z3Omega ^ 2 • floquetShiftC3 + (z3Omega ^ 2) ^ 2 • (floquetShiftC3 * floquetShiftC3)) = 0 := by
    simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hC_C2, hpow3, hC2_C2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply]
    have h4 : z3Omega ^ 4 = z3Omega := by
      calc z3Omega ^ 4 = z3Omega ^ 3 * z3Omega := by ring
        _ = 1 * z3Omega := by rw [hcube]
        _ = z3Omega := one_mul _
    calc (1 : Matrix (Fin 3) (Fin 3) ℂ) i j + z3Omega ^ 2 * floquetShiftC3 i j +
          (z3Omega ^ 2) ^ 2 * (floquetShiftC3 * floquetShiftC3) i j +
          (floquetShiftC3 i j + z3Omega ^ 2 * (floquetShiftC3 * floquetShiftC3) i j +
          (z3Omega ^ 2) ^ 2 * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j) +
          ((floquetShiftC3 * floquetShiftC3) i j + z3Omega ^ 2 * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j +
          (z3Omega ^ 2) ^ 2 * floquetShiftC3 i j)
        = ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j + floquetShiftC3 i j +
            (floquetShiftC3 * floquetShiftC3) i j) * (1 + z3Omega ^ 2 + z3Omega ^ 4) := by ring
      _ = ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j + floquetShiftC3 i j +
            (floquetShiftC3 * floquetShiftC3) i j) * (1 + z3Omega ^ 2 + z3Omega) := by rw [h4]
      _ = ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j + floquetShiftC3 i j +
            (floquetShiftC3 * floquetShiftC3) i j) * 0 := by
            congr 1; linear_combination hsum
      _ = 0 := mul_zero _
  rw [h_zero, smul_zero]

#print axioms floquet_3T_subharmonic_freq
#print axioms floquet_T_to_3T_period_ratio
#print axioms z3_subharmonic_distinct_from_z2
#print axioms l79_delay_period_matching
#print axioms floquetShiftC3_sq
#print axioms floquetShiftC3_cube_eq_one
#print axioms floquetShiftC3_trace_zero
#print axioms floquetShiftC3_det_eq_one
#print axioms floquetShiftC3_orthogonal
#print axioms floquetShiftC3_eig_one
#print axioms floquetShiftC3_eig_omega
#print axioms floquetShiftC3_eig_omega_sq
#print axioms z3_omega_conj_eq_sq
#print axioms z3_character_orthogonality_01
#print axioms z3_character_orthogonality_02
#print axioms z3_character_orthogonality_12
#print axioms z3Proj_sum_eq_one
#print axioms z3Proj_idempotent_zero
#print axioms z3Proj_idempotent_one
#print axioms z3Proj_orthogonal_zero_one

end UHFT.TrackII.Z3DiscreteTimeCrystalAndFloquet20
